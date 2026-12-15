module

public import Proofs.AbelianHeights.CorollariesNormIff

@[expose] public section

namespace Corollaries

open WeierstrassCurve

variable {p : ℕ} [Fact p.Prime]

private theorem norm_le_lem_548 {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ < 1) : ‖a * b‖ < 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg b) ha).trans_lt hb

private theorem padic_norm_le_lem_14 {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a * b‖ ≤ 1 := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg b) ha).trans hb

private theorem norm_lt_lem_20 {a b : ℚ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a + b‖ < 1 :=
  (IsUltrametricDist.norm_add_le_max a b).trans_lt (max_lt ha hb)

private theorem norm_le_lem_698 {a b : ℚ_[p]} (ha : ‖a‖ < 1) (hb : ‖b‖ < 1) : ‖a - b‖ < 1 := by
  rw [sub_eq_add_neg]
  exact norm_lt_lem_20 ha (by rwa [norm_neg])

private theorem padic_norm_le_lem_6 {a b : ℚ_[p]} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) : ‖a + b‖ ≤ 1 :=
  (IsUltrametricDist.norm_add_le_max a b).trans (max_le ha hb)

private theorem norm_le_lem_14 (n : ℕ) : ‖(n : ℚ_[p])‖ ≤ 1 := by
  exact_mod_cast Padic.norm_int_le_one (n : ℤ)

private theorem norm_lt_lem_26 (W : WeierstrassCurve ℚ_[p]) {x y : ℚ_[p]}
    (h₁ : ‖W.a₁‖ ≤ 1) (h₂ : ‖W.a₂‖ ≤ 1) (h_ne_zero_hyp_388 : ‖W.b₄‖ < 1)
    (h_eq_hyp_7738 : ‖W.b₆‖ < 1) (h_eq_hyp_9462 : ‖W.b₈‖ < 1) (heq : W.toAffine.Equation x y) (hx : ‖x‖ ≤ 1)
    (hA : ‖2 * y + W.a₁ * x + W.a₃‖ < 1)
    (hB : ‖W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)‖ < 1) : ‖x‖ < 1 := by
  rw [Affine.equation_iff] at heq
  set A := 2 * y + W.a₁ * x + W.a₃
  set B := W.a₁ * y - (3 * x ^ 2 + 2 * W.a₂ * x + W.a₄)
  have h_step_hyp_60530 : ‖2 * x‖ ≤ 1 := padic_norm_le_lem_14 (by exact_mod_cast norm_le_lem_14 2) hx
  have h_eq_hyp_4680 : ‖3 * x‖ ≤ 1 := padic_norm_le_lem_14 (by exact_mod_cast norm_le_lem_14 3) hx
  have h_eq_hyp_6100 : ‖x ^ 2 * (W.b₂ + 4 * x)‖ < 1 := by
    have e : x ^ 2 * (W.b₂ + 4 * x) = A * A - 2 * x * W.b₄ - W.b₆ := by
      simp only [A, b₂, b₄, b₆]; linear_combination (-4) * heq
    rw [e]
    exact norm_le_lem_698 (norm_le_lem_698 (norm_le_lem_548 hA.le hA) (norm_le_lem_548 h_step_hyp_60530 h_ne_zero_hyp_388))
      h_eq_hyp_7738
  have h_mem_hyp_2252 : ‖x ^ 3 * (W.b₂ + 3 * x)‖ < 1 := by
    have e : x ^ 3 * (W.b₂ + 3 * x) = W.a₁ * A * B - B * B + (W.a₂ + 3 * x) * A * A - W.b₈ -
        3 * x * W.b₆ - 3 * x * x * W.b₄ := by
      simp only [A, B, b₂, b₄, b₆, b₈]
      linear_combination (-(W.a₁ ^ 2 + 4 * W.a₂ + 12 * x)) * heq
    rw [e]
    have h_eq_hyp_1104 := padic_norm_le_lem_14 h₁ hA.le
    have h_eq_hyp_1108 := padic_norm_le_lem_14 (padic_norm_le_lem_6 h₂ h_eq_hyp_4680) hA.le
    exact norm_le_lem_698 (norm_le_lem_698 (norm_le_lem_698 (norm_lt_lem_20
      (norm_le_lem_698 (norm_le_lem_548 h_eq_hyp_1104 hB) (norm_le_lem_548 hB.le hB))
      (norm_le_lem_548 h_eq_hyp_1108 hA)) h_eq_hyp_9462) (norm_le_lem_548 h_eq_hyp_4680 h_eq_hyp_7738))
      (norm_le_lem_548 (padic_norm_le_lem_14 h_eq_hyp_4680 hx) h_ne_zero_hyp_388)
  by_contra hlt
  have hx₁ : ‖x‖ = 1 := le_antisymm hx (not_lt.1 hlt)
  rw [norm_mul, norm_pow, hx₁, one_pow, one_mul] at h_eq_hyp_6100 h_mem_hyp_2252
  have hdiff : x = W.b₂ + 4 * x - (W.b₂ + 3 * x) := by ring
  exact hlt (hdiff ▸ norm_le_lem_698 h_eq_hyp_6100 h_mem_hyp_2252)

theorem abelian_heights_eq_lem_2298 : IsPrimeNormLtPred2 := by
  intro p _ W x y hW heq ⟨hx, hA, hB⟩
  obtain ⟨-, h₄, h₆, h₈, -⟩ := hW
  have hcoe (z : ℤ_[p]) : algebraMap ℤ_[p] ℚ_[p] z = z := PadicInt.algebraMap_apply z
  refine norm_lt_lem_26 _ ?_ ?_ ?_ ?_ ?_ heq hx ?_ ?_ <;>
    simp only [baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_b₄, map_b₆, map_b₈,
      hcoe, ← PadicInt.norm_def, PadicInt.norm_le_one, PadicInt.norm_lt_one_iff_dvd] at *
  exacts [h₈.trans h₄, h₈.trans h₆, h₈, hA, hB]

end Corollaries
