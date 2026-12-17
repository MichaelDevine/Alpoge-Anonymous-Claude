import Proofs.IntermediateField.IntermediateFieldValuationPoly30

noncomputable section

namespace aux_sym_5167.AuxNs6225.aux_sym_170

open Filter IntermediateField
open scoped Pointwise Classical

namespace IntermediateFieldEventuallyNs

theorem aux_eq_lem_12364 {K : Type} [Field K] [CharZero K] (s : Set K) :
    adjoin ℚ (insert 1 s) = adjoin ℚ s := by
  apply le_antisymm
  · rw [adjoin_le_iff]
    rintro x (rfl | hx)
    · exact one_mem _
    · exact subset_adjoin _ _ hx
  · exact adjoin.mono _ _ _ (Set.subset_insert _ _)

end IntermediateFieldEventuallyNs

theorem aux_sym_9356 : auxDef_1221 := by
  intro _ halg h_step_3747 I U K _ _ _ φ κ _ a hφ ha ι _ c
  let := Fintype.ofFinite κ
  let := Fintype.ofFinite ι
  obtain ⟨h1, h2, h3⟩ := h_step_3747 I U K φ κ a hφ ha
  set H : Finset K := insert 1 (Finset.univ.image a) with hH
  set S : Finset K := insert 1 (Finset.univ.image c) with hS
  have h_step_6656 : (1 : K) ∈ H := Finset.mem_insert_self _ _
  have hS1 : (1 : K) ∈ S := Finset.mem_insert_self _ _
  have hE : adjoin ℚ (H : Set K) = adjoin ℚ (Set.range a) := by
    rw [← IntermediateFieldEventuallyNs.aux_eq_lem_12364 (Set.range a)]
    congr 1
    simp [H]
  have h_step_35348 : Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K := hE ▸ ha
  obtain ⟨f, n, hf, hdom⟩ := halg K H S h_step_6656 h_step_35348
  have h_step_44403 : ∃ s ∈ H, s ≠ 0 := ⟨1, h_step_6656, one_ne_zero⟩
  have h_step_25954 : ∃ s ∈ S, s ≠ 0 := ⟨1, hS1, one_ne_zero⟩
  have h_step_1698 : ∀ k : ℕ, ∃ s ∈ H ^ k, s ≠ 0 := fun k => ⟨1 ^ k, Finset.pow_mem_pow h_step_6656, by simp⟩
  have h_step_19171 : ∃ s ∈ {f} * S, s ≠ 0 :=
    ⟨f * 1, Finset.mul_mem_mul (Finset.mem_singleton_self f) hS1, by simpa using hf⟩
  have aux_sym_5406 : ∀ k : ℕ, ∀ᶠ i in U, aux_decl_381 (φ i) (H ^ k) = k * aux_decl_381 (φ i) H := by
    intro k
    induction k with
    | zero => exact Eventually.of_forall fun i => by rw [pow_zero, ← Finset.singleton_one, h2]; simp
    | succ k ih =>
      filter_upwards [(h1 (H ^ k) H (h_step_1698 k) h_step_44403).1, ih] with i hi hik
      rw [pow_succ, hi.2, hik]
      push_cast
      ring
  obtain ⟨C, hC⟩ := (h1 ({f} * S) (H ^ n) h_step_19171 (h_step_1698 n)).2 hdom
  refine ⟨n + |C|, ?_⟩
  filter_upwards [hC, aux_sym_5406 n, (h1 {f} S ⟨f, Finset.mem_singleton_self f, hf⟩ h_step_25954).1,
    (h1 H H h_step_44403 h_step_44403).1, h3 κ a, h3 ι c] with i h_step_38903 hni aux_sym_3593 h_step_8519 h_step_42719 hSt
  rw [aux_sym_3593.2, h2, zero_add, hni, hSt, h_step_42719] at h_step_38903
  rw [h_step_42719] at h_step_8519
  have h0 := h_step_8519.1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [abs_nonneg C, le_abs_self C, mul_nonneg (abs_nonneg C) h0, mul_nonneg hn h0]

end aux_sym_5167.AuxNs6225.aux_sym_170
