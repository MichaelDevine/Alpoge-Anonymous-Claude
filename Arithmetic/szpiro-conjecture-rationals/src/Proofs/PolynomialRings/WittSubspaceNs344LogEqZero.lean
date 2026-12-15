module
public import Proofs.WittSubspace.WittSubspaceNs344WittSubspaceNs12

@[expose] public section

open MvPolynomial

namespace Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344

private theorem log_eq_zero_lem_24 (x : ℤ) : 0 ≤ Arithmetic2.artinGaloisDef x := Real.log_nonneg (le_max_left _ _)

private theorem log_eq_zero_lem_4 : Arithmetic2.artinGaloisDef 0 = 0 := by
  simp [Arithmetic2.artinGaloisDef]

private theorem log_abs_le_lem_56 (x y : ℤ) : Arithmetic2.artinGaloisDef (x - y) ≤ Arithmetic2.artinGaloisDef x + Arithmetic2.artinGaloisDef y + Real.log 2 := by
  unfold Arithmetic2.artinGaloisDef
  have hu : (1 : ℝ) ≤ max 1 |(x : ℝ)| := le_max_left _ _
  have core_arithmetic_eq_lem_15176 : (1 : ℝ) ≤ max 1 |(y : ℝ)| := le_max_left _ _
  have hxu : |(x : ℝ)| ≤ max 1 |(x : ℝ)| := le_max_right _ _
  have hyv : |(y : ℝ)| ≤ max 1 |(y : ℝ)| := le_max_right _ _
  have h_eq_hyp_6180 : |((x - y : ℤ) : ℝ)| ≤ |(x : ℝ)| + |(y : ℝ)| := by
    have h := abs_add_le (x : ℝ) (-(y : ℝ))
    rw [abs_neg, ← sub_eq_add_neg] at h
    push_cast
    exact h
  have hmax : max 1 |((x - y : ℤ) : ℝ)| ≤ 2 * max 1 |(x : ℝ)| * max 1 |(y : ℝ)| := by
    apply max_le <;> nlinarith
  calc Real.log (max 1 |((x - y : ℤ) : ℝ)|)
      ≤ Real.log (2 * max 1 |(x : ℝ)| * max 1 |(y : ℝ)|) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) hmax
    _ = Real.log (max 1 |(x : ℝ)|) + Real.log (max 1 |(y : ℝ)|) + Real.log 2 := by
        rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) (by linarith)]
        ring

theorem coeff_exists_of_mvpoly_poly_lem_4 {ι ι' : Type} {e : ι → ι'} (he : Function.Injective e)
    (F : MvPolynomial ι ℤ) (b m : ι' →₀ ℕ) :
    (rename e F * monomial b 1).coeff m = 0 ∨ ∃ c, (rename e F * monomial b 1).coeff m = F.coeff c := by
  rw [coeff_mul_monomial']
  split_ifs with h
  · rw [mul_one]
    by_cases hd : ∃ u, Finsupp.mapDomain e u = m - b
    · obtain ⟨u, hu⟩ := hd
      rw [← hu]
      exact Or.inr ⟨u, coeff_rename_mapDomain e he F u⟩
    · push_neg at hd
      exact Or.inl (coeff_rename_eq_zero e F _ fun u hu => absurd hu (hd u))
  · exact Or.inl rfl

theorem deg_tot_deg_le_lem_2 {ι : Type} (b : ι →₀ ℕ) :
    (monomial b (1 : ℤ)).totalDegree ≤ b.degree :=
  (totalDegree_monomial b one_ne_zero).le

theorem coeff_eq_lem_66 : MvpolyPolyInjStruct8 := by
  unfold MvpolyPolyInjStruct8
  intro ι ι' e k k' Q J F a a' he h_le_hyp_10838 hF ha ha'
  unfold Arithmetic2.ArtinGaloisNs60 at hF ⊢
  obtain ⟨IsPolyCoeffNatDegLePred6, hcoeff⟩ := hF
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q := Nat.cast_nonneg Q
  have matrix_eq_zero_lem_168 : 0 ≤ J := by linarith
  have h_step_hyp_47216 : ∀ c : ℤ, (c = 0 ∨ ∃ d, c = F.coeff d) → 3 * (Q : ℝ) * Arithmetic2.artinGaloisDef c ≤ J := by
    rintro c (rfl | ⟨d, rfl⟩)
    · rw [log_eq_zero_lem_4, mul_zero]
      exact matrix_eq_zero_lem_168
    · have h := hcoeff d
      push_cast at h
      exact h
  have h_finrank_le_hyp_42 : ∀ b : ι' →₀ ℕ, k + b.degree ≤ k' → (rename e F * monomial b 1).totalDegree ≤ k' := by
    intro b hb
    calc (rename e F * monomial b 1).totalDegree
        ≤ (rename e F).totalDegree + (monomial b (1 : ℤ)).totalDegree := totalDegree_mul _ _
      _ ≤ F.totalDegree + b.degree :=
          Nat.add_le_add (totalDegree_rename_le _ _) (deg_tot_deg_le_lem_2 b)
      _ ≤ k' := by omega
  refine ⟨⟨h_finrank_le_hyp_42 a ha, fun m => ?_⟩, ⟨?_, fun m => ?_⟩⟩
  · have h1 := h_step_hyp_47216 _ (coeff_exists_of_mvpoly_poly_lem_4 he F a m)
    have h2 := mul_nonneg h_ne_zero_hyp_604 (log_eq_zero_lem_24 ((rename e F * monomial a 1).coeff m))
    nlinarith
  · rw [mul_sub]
    exact (totalDegree_sub _ _).trans (max_le (h_finrank_le_hyp_42 a ha) (h_finrank_le_hyp_42 a' ha'))
  · rw [mul_sub, coeff_sub]
    have h1 := h_step_hyp_47216 _ (coeff_exists_of_mvpoly_poly_lem_4 he F a m)
    have h2 := h_step_hyp_47216 _ (coeff_exists_of_mvpoly_poly_lem_4 he F a' m)
    have diff_on_diff_exists_lem_8 : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9
      linarith
    have h3 := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 h_ne_zero_hyp_604
    have h4 := mul_le_mul_of_nonneg_left (log_abs_le_lem_56 ((rename e F * monomial a 1).coeff m)
      ((rename e F * monomial a' 1).coeff m)) h_ne_zero_hyp_604
    nlinarith

end Arithmetic2.WittSubspaceWeightNs10.WittSubspaceNs344
