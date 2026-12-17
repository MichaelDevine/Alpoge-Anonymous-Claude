import Proofs.NumberField.NumberFieldPlaceMvpoly9

noncomputable section
namespace aux_sym_5167.AuxNs1036
open NumberField Module aux_sym_5167.V.AuxNs391 aux_sym_5167.aux_sym_10058 aux_sym_5167.AuxNs108
open aux_sym_4157 (ht)

private theorem aux_sym_6339 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem aux_sym_5700 {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ aux_decl_136 c := by
  unfold aux_decl_136
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => aux_sym_6339 (c j)]

private theorem aux_le_lem_9731 (K : Type) [Field K] [NumberField K] : 0 ≤ numberFieldFinrankLogDef_102 K := by
  unfold numberFieldFinrankLogDef_102
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg _)

private theorem le_of_number_field_lem_18 (K : Type) [Field K] [NumberField K] : 0 ≤ aux_sym_7889 K := by
  unfold aux_sym_7889
  linarith [Real.log_natCast_nonneg (finrank ℚ K), aux_le_lem_9731 K]

private theorem aux_le_lem_10651 (n : ℕ) : n ≤ (n + 1) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Nat.le_succ n).trans (Nat.le_self_pow hn.ne' (n + 1))

private theorem aux_le_lem_3825 (k K s y : ℕ) :
    k ≤ 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
  have hX : 0 < 20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
    have := (s + 2).factorial_pos
    positivity
  calc k = k * 1 := (mul_one k).symm
    _ ≤ k * (20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1)))) :=
        Nat.mul_le_mul_left k hX
    _ = 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by ring

theorem aux_lem_3793 : AuxNs1026 := by
  intro F _ _ K k s r W T y g γ _ c J _ _ hK h_step_33947 hKW hT h_step_53399 aux_sym_5952
  refine ⟨(aux_le_lem_3825 k K s y).trans (hT.trans (h_step_33947.trans h_step_53399)),
    hK.trans ((aux_le_lem_10651 K).trans (hKW.trans h_step_53399)), ?_⟩
  exact (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (aux_sym_5700 c) (le_of_number_field_lem_18 F))).trans aux_sym_5952

end aux_sym_5167.AuxNs1036
