module

public import Proofs.WittSubspace.LiouvilleMeasureExtractiWittSubspaceNs1116Part2

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)]
  [∀ v, Fintype (Y v)] [∀ v, Fintype (Z v)] {F : LogPlacedTensorCost P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ}
  {y : V → P} {S : (∀ v, X v) → ℚ} {T : (∀ v, Y v) → ℚ} {r : ℝ}

set_option linter.unusedSectionVars false

private theorem sum_le_of_exp_lem (hG : F.g y ≤ G) (h_ne_zero_hyp_1506 : 0 < G) {J : ℕ} {t : Fin J → (∀ v, X v) → ℚ}
    {m : Fin J → ℤ} (hw : ∑ j, Real.exp ((F.val (core_arithmetic_eq_lem_4396 (t j) y) - m j) / G) ≤ Real.exp (r / G))
    {B : ℝ} {s : Finset (Fin J)} (hs : ∀ j ∈ s, m j ≤ B) (h0 : ∑ j ∈ s, t j ≠ 0) :
    F.val (core_arithmetic_eq_lem_4396 (∑ j ∈ s, t j) y) ≤ r + B := by
  rw [← div_le_div_iff_of_pos_right h_ne_zero_hyp_1506, ← Real.exp_le_exp, add_div, Real.exp_add]
  calc Real.exp _ ≤ _ := F.exp_sum_le_lem_30 s (nonempty_of_sum_ne_zero h0) t y hG h_ne_zero_hyp_1506
    _ ≤ ∑ j ∈ s, Real.exp ((F.val (core_arithmetic_eq_lem_4396 (t j) y) - m j) / G) * Real.exp (B / G) :=
      sum_le_sum fun j hj => by
        rw [← Real.exp_add, Real.exp_le_exp, ← add_div]
        gcongr
        linarith [hs j hj]
    _ ≤ _ := by
      rw [← sum_mul]
      gcongr
      exact (sum_le_sum_of_subset_of_nonneg (subset_univ s) fun _ _ _ => by positivity).trans hw

theorem WittSubspaceNs1116.core_arithmetic_exists_lem (hG : F.g y ≤ G) (h_ne_zero_hyp_1506 : 0 < G) (h : WittSubspaceNs1116 F ℓ G y S r)
    (hS : Integral S) (B : ℝ) :
    ∃ (b : ℕ) (U : (∀ v, X v) → ℚ), Integral U ∧ (∀ x, ∃ k : ℤ, S x - U x = ℓ ^ b * k) ∧ B ≤ b ∧
      (U ≠ 0 → F.val (core_arithmetic_eq_lem_4396 U y) ≤ r + B) := by
  rcases le_or_gt B 0 with hB | hB
  · exact ⟨0, 0, fun _ => ⟨0, by simp⟩, fun x => (hS x).imp fun n hn => by simp [hn], by simpa,
      fun h => (h rfl).elim⟩
  obtain ⟨J, t, m, hm, rfl, hw⟩ := h
  let s := univ.filter fun j => (m j : ℝ) < B
  rw [← sum_add_sum_compl s] at hS ⊢
  have hE : WittSubspaceNs760 ℓ ⌈B⌉₊ (∑ j ∈ sᶜ, t j) := WittSubspaceNs760.core_arithmetic_prop_lem_8 fun j hj => (hm j).mono <|
    (Int.natCast_ceil_eq_ceil hB.le).trans_le (Int.ceil_le.2 (by simpa [s] using hj))
  have hR : WittSubspaceNs760 ℓ 0 (∑ j ∈ s, t j) := by
    simpa using (WittSubspaceNs760.combinatorics_graph_prop_lem_4 hS).core_arithmetic_prop_lem_12 (hE.mono (Nat.cast_nonneg _))
  obtain ⟨M, h_eq_hyp_4702, h_log_hyp_324⟩ := hR.core_arithmetic_lt_lem_66 ⌈B⌉₊
  refine ⟨_, _, h_eq_hyp_4702, WittSubspaceNs760.schemes_curves_eq_lem_2302 (S := _ - _) (by rw [← sub_add_eq_add_sub]; exact h_log_hyp_324.add hE)
    fun x => ⟨_, by rw [Pi.sub_apply, (hS x).choose_spec, (h_eq_hyp_4702 x).choose_spec, ← Int.cast_sub]⟩,
    Nat.le_ceil B, fun hU => (F.smul (fun h => hU (by simp [h])) _ _).trans_le ?_⟩
  exact sum_le_of_exp_lem hG h_ne_zero_hyp_1506 hw (fun j hj => (mem_filter.1 hj).2.le) fun h => hU (by simp [h])

end PlacedTensorLiouville.LiouvilleMeasureExtraction
