import Proofs.NumberField.NumberFieldFinrankLog12

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module aux_sym_5167.V aux_sym_5167.V.AuxNs391 aux_sym_5167.aux_sym_10058.aux_sym_5681 aux_sym_5167.AuxNs108
open aux_sym_4157 (ht)

namespace AuxNs808

private theorem aux_sym_6339 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_sym_5700 {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ aux_decl_136 c := by
  unfold aux_decl_136
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => aux_sym_6339 (c j)]

private theorem aux_le_lem_4571 (g d : ℕ) {h : ℝ} (hh : 0 ≤ h) :
    h + ((g : ℝ) + 1) ^ d * (g * h) ≤ (((g + 1) ^ (d + 1) : ℕ) : ℝ) * h := by
  have h1 : (1 : ℝ) ≤ ((g : ℝ) + 1) ^ d := one_le_pow₀ (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)])
  push_cast
  rw [pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right h1 hh]

private theorem aux_le_lem_3674 (h_step_21305 : auxDef_5624) (d L : ℕ) : 2 ^ 2 ^ L ≤ auxDef_12947 d L :=
  (Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega))).trans
    (h_step_21305 d _)

end AuxNs808

open AuxNs808 in
theorem aux_lem_18515 : AuxNs808 := by
  intro _ hnext h_step_7145 h_step_21305 h_step_25701 hmono k F _ _ _ _ _ d n L s x₀ 𝓛 c hd h0 h1 hs hsize h_step_37160 hL h_step_36500 h_step_16030
  have hrel : mvpolyDef_257 (auxDef_12947 d L) (auxDef_12947 d L * aux_decl_136 c) (aux_sym_10132 k d x₀ ∘ 𝓛.e) :=
    h_step_7145 k F d n L x₀ 𝓛 c hd h0 h1 hsize h_step_37160 (by omega) hL h_step_36500 h_step_16030
  obtain ⟨h_step_9654, c', hsz', hst', hs', h_step_43670⟩ :=
    hnext k d _ 𝓛 c _ _ (hmono _ _ 𝓛 _ _ (aux_le_lem_3674 h_step_21305 d L) hsize) h_step_37160 hrel
  refine ⟨h_step_9654, c', by omega, hmono _ _ h_step_9654 _ _ (h_step_25701 d L) hsz', hst', ?_⟩
  exact h_step_43670.trans (aux_le_lem_4571 _ d (aux_sym_5700 c))

end aux_sym_5167.AuxNs1036
