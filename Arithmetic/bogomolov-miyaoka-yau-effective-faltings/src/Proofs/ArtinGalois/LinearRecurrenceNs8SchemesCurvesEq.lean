import Proofs.ArtinGalois.LinearRecurrenceNs8MatrixPred2

noncomputable section

namespace Arithmetic2.Parshin.LinearRecurrenceNs8

open Filter IntermediateField
open scoped Pointwise Classical

namespace ArtinGaloisNs2088

theorem schemes_curves_eq_lem_3028 {K : Type} [Field K] [CharZero K] (s : Set K) :
    adjoin ℚ (insert 1 s) = adjoin ℚ s := by
  apply le_antisymm
  · rw [adjoin_le_iff]
    rintro x (rfl | hx)
    · exact one_mem _
    · exact subset_adjoin _ _ hx
  · exact adjoin.mono _ _ _ (Set.subset_insert _ _)

end ArtinGaloisNs2088

theorem artin_galois_eq_lem_8928 : IsArtinGaloisEqPred154 := by
  intro _ halg h_log_height_sum_hyp I U K _ _ _ φ κ _ a hφ ha ι _ c
  let := Fintype.ofFinite κ
  let := Fintype.ofFinite ι
  obtain ⟨h1, h2, h3⟩ := h_log_height_sum_hyp I U K φ κ a hφ ha
  set H : Finset K := insert 1 (Finset.univ.image a) with hH
  set S : Finset K := insert 1 (Finset.univ.image c) with hS
  have h_le_hyp_1782 : (1 : K) ∈ H := Finset.mem_insert_self _ _
  have hS1 : (1 : K) ∈ S := Finset.mem_insert_self _ _
  have hE : adjoin ℚ (H : Set K) = adjoin ℚ (Set.range a) := by
    rw [← ArtinGaloisNs2088.schemes_curves_eq_lem_3028 (Set.range a)]
    congr 1
    simp [H]
  have h_analytic_hyp_18 : Algebra.IsAlgebraic (adjoin ℚ (H : Set K)) K := hE ▸ ha
  obtain ⟨f, n, hf, hdom⟩ := halg K H S h_le_hyp_1782 h_analytic_hyp_18
  have h_step_hyp_50168 : ∃ s ∈ H, s ≠ 0 := ⟨1, h_le_hyp_1782, one_ne_zero⟩
  have h_exists_hyp_236 : ∃ s ∈ S, s ≠ 0 := ⟨1, hS1, one_ne_zero⟩
  have h_exists_hyp_2 : ∀ k : ℕ, ∃ s ∈ H ^ k, s ≠ 0 := fun k => ⟨1 ^ k, Finset.pow_mem_pow h_le_hyp_1782, by simp⟩
  have h_exists_hyp_176 : ∃ s ∈ {f} * S, s ≠ 0 :=
    ⟨f * 1, Finset.mul_mem_mul (Finset.mem_singleton_self f) hS1, by simpa using hf⟩
  have deriv_coeff_nat_deg_le_lem_6 : ∀ k : ℕ, ∀ᶠ i in U, mvpoly_poly_lin_indep_le_lem (φ i) (H ^ k) = k * mvpoly_poly_lin_indep_le_lem (φ i) H := by
    intro k
    induction k with
    | zero => exact Eventually.of_forall fun i => by rw [pow_zero, ← Finset.singleton_one, h2]; simp
    | succ k ih =>
      filter_upwards [(h1 (H ^ k) H (h_exists_hyp_2 k) h_step_hyp_50168).1, ih] with i hi hik
      rw [pow_succ, hi.2, hik]
      push_cast
      ring
  obtain ⟨C, hC⟩ := (h1 ({f} * S) (H ^ n) h_exists_hyp_176 (h_exists_hyp_2 n)).2 hdom
  refine ⟨n + |C|, ?_⟩
  filter_upwards [hC, deriv_coeff_nat_deg_le_lem_6 n, (h1 {f} S ⟨f, Finset.mem_singleton_self f, hf⟩ h_exists_hyp_236).1,
    (h1 H H h_step_hyp_50168 h_step_hyp_50168).1, h3 κ a, h3 ι c] with i h_step_hyp_44032 hni artin_galois_exists_lem_314 h_ne_zero_hyp_280 h_eq_hyp_7448 hSt
  rw [artin_galois_exists_lem_314.2, h2, zero_add, hni, hSt, h_eq_hyp_7448] at h_step_hyp_44032
  rw [h_eq_hyp_7448] at h_ne_zero_hyp_280
  have h0 := h_ne_zero_hyp_280.1
  have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  nlinarith [abs_nonneg C, le_abs_self C, mul_nonneg (abs_nonneg C) h0, mul_nonneg hn h0]

end Arithmetic2.Parshin.LinearRecurrenceNs8
