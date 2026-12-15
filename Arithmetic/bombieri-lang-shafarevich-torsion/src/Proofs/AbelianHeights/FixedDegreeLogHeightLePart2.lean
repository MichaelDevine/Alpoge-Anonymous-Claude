import Proofs.CoreArithmetic.FixedDegreeCoreArithmetic2110

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Arithmetic2.V Arithmetic2.V.WittSubspaceNs66 Arithmetic2.AllDegreesForm.WittSubspaceNs612 Arithmetic2.RelativeForm
open AbcStatement (ht)

namespace AbelianHeightsNs58

private theorem log_height_le_lem_88 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem sum_le_lem_770 {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ height_2 c := by
  unfold height_2
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => log_height_le_lem_88 (c j)]

private theorem abelian_heights_le_lem_526 (g d : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    h + ((g : ℝ) + 1) ^ d * (g * h) ≤ (((g + 1) ^ (d + 1) : ℕ) : ℝ) * h := by
  have h1 : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ d := one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  push_cast
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right h1 hh]

private theorem abelian_heights_le_lem_448 (h_step_hyp_24042 : IsCoreArithmeticLePred194) (d L : ℕ) : 2 ^ 2 ^ L ≤ coreArithmeticDef_2668 d L :=
  (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))).trans
    (h_step_hyp_24042 d _)

end AbelianHeightsNs58

open AbelianHeightsNs58 in
theorem abelian_heights_eq_lem_1792 : AbelianHeightsNs58 := by
  intro _ hnext h_step_hyp_8128 h_step_hyp_24042 h_step_hyp_29076 hmono k F _ _ _ _ _ d n L s x₀ 𝓛 c hd h0 h1 hs hsize h_step_hyp_42128 hL h_step_hyp_41356 h_finrank_le_hyp_52
  have hrel : IsMvpolyPolyExistsPred246 (coreArithmeticDef_2668 d L) (coreArithmeticDef_2668 d L * height_2 c) (coeffDef_90 k d x₀ ∘ 𝓛.e) :=
    h_step_hyp_8128 k F d n L x₀ 𝓛 c hd h0 h1 hsize h_step_hyp_42128 (by omega) hL h_step_hyp_41356 h_finrank_le_hyp_52
  obtain ⟨h_step_hyp_10992, c', hsz', hst', hs', h_eq_hyp_7622⟩ :=
    hnext k d _ 𝓛 c _ _ (hmono _ _ 𝓛 _ _ (abelian_heights_le_lem_448 h_step_hyp_24042 d L) hsize) h_step_hyp_42128 hrel
  refine ⟨h_step_hyp_10992, c', by omega, hmono _ _ h_step_hyp_10992 _ _ (h_step_hyp_29076 d L) hsz', hst', ?_⟩
  exact h_eq_hyp_7622.trans (abelian_heights_le_lem_526 _ d (sum_le_lem_770 c))

end Arithmetic2.FixedDegree
