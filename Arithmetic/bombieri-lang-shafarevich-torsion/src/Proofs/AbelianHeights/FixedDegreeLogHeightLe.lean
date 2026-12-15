import Proofs.WittSubspace.FixedDegreeHypFinPlaceMatrix

noncomputable section
namespace Arithmetic2.FixedDegree
open NumberField Module Arithmetic2.V.WittSubspaceNs66 Arithmetic2.AllDegreesForm Arithmetic2.RelativeForm
open AbcStatement (ht)

private theorem log_height_le_lem_88 {K : Type} [Field K] [NumberField K] (x : K) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ x) (Nat.cast_nonneg _)

private theorem sum_le_lem_770 {K γ : Type} [Field K] [NumberField K] [Fintype γ] (c : γ → K) :
    0 ≤ height_2 c := by
  unfold height_2
  linarith [Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) => log_height_le_lem_88 (c j)]

private theorem log_le_lem_1510 (K : Type) [Field K] [NumberField K] : 0 ≤ discrFinrankLogDef_4 K := by
  unfold discrFinrankLogDef_4
  have hd : (1 : ℝ) ≤ |(discr K : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact div_nonneg (Real.log_nonneg hd) (Nat.cast_nonneg _)

private theorem finrank_le_lem_40 (K : Type) [Field K] [NumberField K] : 0 ≤ finrankLogDef_14 K := by
  unfold finrankLogDef_14
  linarith [Real.log_natCast_nonneg (finrank ℚ K), log_le_lem_1510 K]

private theorem abs_le_lem_2456 (n : ℕ) : n ≤ (n + 1) ^ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · exact (Nat.le_succ n).trans (Nat.le_self_pow hn.ne' (n + 1))

private theorem abelian_heights_le_lem_458 (k K s y : ℕ) :
    k ≤ 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
  have hX : 0 < 20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by
    have := (s + 2).factorial_pos
    positivity
  calc k = k * 1 := (mul_one k).symm
    _ ≤ k * (20 * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1)))) :=
        Nat.mul_le_mul_left k hX
    _ = 20 * k * (K + 1) ^ 2 * (2 ^ s * (s + 2).factorial * (y + 12 * (K + 1))) := by ring

theorem abelian_heights_eq_lem_340 : ArtinGaloisBoundsNs := by
  intro F _ _ K k s r W T y g γ _ c J _ _ hK h_eq_hyp_5894 hKW hT h_nat_deg_le_hyp_114 matrix_eq_zero_lem_168
  refine ⟨(abelian_heights_le_lem_458 k K s y).trans (hT.trans (h_eq_hyp_5894.trans h_nat_deg_le_hyp_114)),
    hK.trans ((abs_le_lem_2456 K).trans (hKW.trans h_nat_deg_le_hyp_114)), ?_⟩
  exact (mul_nonneg (Nat.cast_nonneg _)
    (add_nonneg (sum_le_lem_770 c) (finrank_le_lem_40 F))).trans matrix_eq_zero_lem_168

end Arithmetic2.FixedDegree
