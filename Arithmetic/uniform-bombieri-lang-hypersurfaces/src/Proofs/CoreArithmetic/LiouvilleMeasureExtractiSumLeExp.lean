module

public import Proofs.WittSubspace.LiouvilleMeasureExtractiWittSubspaceNs1116

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace PlacedTensorLiouville.LiouvilleMeasureExtraction
variable {V P : Type} {X Y Z : V → Type} [Fintype V] [DecidableEq V] [∀ v, Fintype (X v)] [∀ v, Fintype (Y v)]
  [∀ v, Fintype (Z v)] {F : LogPlacedTensorCost P} {ℓ : ℕ} [hℓ : Fact ℓ.Prime] {G : ℝ} {y : V → P} {S : (∀ v, X v) → ℚ}
  {T : (∀ v, Y v) → ℚ} {r : ℝ}

set_option linter.unusedSectionVars false

private theorem sum_le_of_exp_lem (hG : F.g y ≤ G) (h_ne_zero_hyp_1506 : 0 < G) {J : ℕ} {t : Fin J → (∀ v, X v) → ℚ} {m : Fin J → ℤ}
    (hw : ∑ j, Real.exp ((F.val (core_arithmetic_eq_lem_4396 (t j) y) - m j) / G) ≤ Real.exp (r / G)) {B : ℝ} {s : Finset (Fin J)}
    (hs : ∀ j ∈ s, m j ≤ B) (h0 : ∑ j ∈ s, t j ≠ 0) : F.val (core_arithmetic_eq_lem_4396 (∑ j ∈ s, t j) y) ≤ r + B := by
  rw [← div_le_div_iff_of_pos_right h_ne_zero_hyp_1506, ← Real.exp_le_exp, add_div, Real.exp_add]
  refine (F.exp_sum_le_lem_30 s (nonempty_of_sum_ne_zero h0) t y hG h_ne_zero_hyp_1506).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    ((sum_le_univ_sum_of_nonneg (s := s) fun _ => (Real.exp_pos _).le).trans hw) (Real.exp_pos _).le)
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [← Real.exp_add, ← add_div, Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (by linarith [hs j hj]) h_ne_zero_hyp_1506.le

theorem WittSubspaceNs1116.core_arithmetic_exists_lem (hG : F.g y ≤ G) (h_ne_zero_hyp_1506 : 0 < G) (h : WittSubspaceNs1116 F ℓ G y S r) (hS : Integral S) (B : ℝ) :
    ∃ (b : ℕ) (U : (∀ v, X v) → ℚ), Integral U ∧ (∀ x, ∃ k : ℤ, S x - U x = ℓ ^ b * k) ∧ B ≤ b ∧
      (U ≠ 0 → F.val (core_arithmetic_eq_lem_4396 U y) ≤ r + B) := by
  classical
  obtain ⟨J, t, m, hm, ht, hw⟩ := h
  rcases le_or_gt B 0 with hB | hB
  · exact ⟨0, 0, fun _ => ⟨0, rfl⟩, fun x => by simpa using hS x, by simpa using hB, fun h => absurd rfl h⟩
  set E := ∑ j with B ≤ m j, t j with h_step_hyp_46612
  set R := ∑ j with ¬B ≤ m j, t j with h_eq_hyp_7114
  have hsplit : S = E + R := ht.trans (sum_filter_add_sum_filter_not _ _ _).symm
  have hE : WittSubspaceNs760 ℓ ⌈B⌉₊ E := WittSubspaceNs760.core_arithmetic_prop_lem_8 fun j hj => (hm j).mono <| by
    rw [Int.natCast_ceil_eq_ceil hB.le]
    exact Int.ceil_le.2 (mem_filter.1 hj).2
  have hR : WittSubspaceNs760 ℓ 0 R := by
    rw [show R = S - E by rw [hsplit, add_sub_cancel_left]]
    exact (WittSubspaceNs760.combinatorics_graph_prop_lem_4 hS).core_arithmetic_prop_lem_12 (hE.mono (Int.natCast_nonneg _))
  obtain ⟨M, hM, h_lt_hyp_276⟩ := hR.core_arithmetic_lt_lem_66 ⌈B⌉₊
  refine ⟨⌈B⌉₊, (M : ℚ) • R, hM, WittSubspaceNs760.schemes_curves_eq_lem_2302 (S := S - (M : ℚ) • R) ?_ fun x => ?_, Nat.le_ceil B, fun hU => ?_⟩
  · rw [hsplit, add_sub_assoc]
    exact hE.add h_lt_hyp_276
  · obtain ⟨a, ha⟩ := hS x
    obtain ⟨b, hb⟩ := hM x
    exact ⟨a - b, by rw [Pi.sub_apply, ha, hb, Int.cast_sub]⟩
  · rw [F.smul (left_ne_zero_of_smul hU)]
    exact sum_le_of_exp_lem hG h_ne_zero_hyp_1506 hw (fun j hj => (not_le.1 (mem_filter.1 hj).2).le) (right_ne_zero_of_smul hU)

end PlacedTensorLiouville.LiouvilleMeasureExtraction
