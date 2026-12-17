module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField9

@[expose] public section

namespace AuxNs3019.AuxNs4284

open Finset Real

private noncomputable def auxDef_10149 (a : ℤ) : ℝ := (max 1 ((a : ℝ) ^ 2))⁻¹

private lemma aux_sym_6618 (a : ℤ) : 0 ≤ auxDef_10149 a := by
  unfold auxDef_10149
  positivity

private lemma aux_eq_lem_14135 {a : ℤ} (ha : a ≠ 0) : auxDef_10149 a = 1 / (a : ℝ) ^ 2 := by
  have : (1 : ℝ) ≤ (a : ℝ) ^ 2 := by
    rw [← sq_abs]
    exact one_le_pow₀ (by exact_mod_cast Int.one_le_abs ha)
  rw [auxDef_10149, max_eq_right this, one_div]

private lemma aux_lem_19761 : HasSum (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) (π ^ 2 / 6) := by
  simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two

private lemma aux_sym_10525 : HasSum auxDef_10149 (1 + π ^ 2 / 6 + π ^ 2 / 6) := by
  refine HasSum.of_nat_of_neg_add_one ((hasSum_nat_add_iff' 1).mp ?_) ?_
  · convert aux_lem_19761 using 1
    · ext n
      rw [aux_eq_lem_14135 (by omega)]
      push_cast
      ring
    · simp [auxDef_10149]
  · convert aux_lem_19761 using 1
    ext n
    rw [aux_eq_lem_14135 (by omega)]
    push_cast
    ring

private lemma aux_sym_7588 (n : Fin 2 → ℤ) {k : ℕ} (hk : 4 ≤ k) :
    (‖n‖ ^ k)⁻¹ ≤ auxDef_10149 (n 0) * auxDef_10149 (n 1) := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [zero_pow (by omega : k ≠ 0)] using
      mul_nonneg (aux_sym_6618 0) (aux_sym_6618 0)
  have hle (i : Fin 2) : |(n i : ℝ)| ≤ ‖n‖ := by
    simpa [Int.norm_eq_abs] using norm_le_pi_norm n i
  have aux_sym_3753 : 1 ≤ ‖n‖ := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
    exact (show (1 : ℝ) ≤ |(n i : ℝ)| by exact_mod_cast Int.one_le_abs hi).trans (hle i)
  have hsq (i : Fin 2) : max 1 ((n i : ℝ) ^ 2) ≤ ‖n‖ ^ 2 := by
    refine max_le (one_le_pow₀ aux_sym_3753) ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (hle i) 2
  have aux_sym_8200 : max 1 ((n 0 : ℝ) ^ 2) * max 1 ((n 1 : ℝ) ^ 2) ≤ ‖n‖ ^ k :=
    calc _ ≤ ‖n‖ ^ 2 * ‖n‖ ^ 2 := mul_le_mul (hsq 0) (hsq 1) (by positivity) (by positivity)
      _ = ‖n‖ ^ 4 := by ring
      _ ≤ ‖n‖ ^ k := pow_le_pow_right₀ aux_sym_3753 hk
  rw [auxDef_10149, auxDef_10149, ← mul_inv]
  exact inv_anti₀ (by positivity) aux_sym_8200

private lemma sum_le_of_finset_lem_52 (s : Finset ℤ) : ∑ a ∈ s, auxDef_10149 a ≤ 5 := by
  refine (sum_le_hasSum s (fun a _ ↦ aux_sym_6618 a) aux_sym_10525).trans ?_
  nlinarith [pi_lt_d2, pi_pos]

theorem aux_lem_4992 : normSumDef := by
  intro k hk
  refine Real.tsum_le_of_sum_le (fun n ↦ by positivity) fun s ↦ ?_
  let pair : (Fin 2 → ℤ) → ℤ × ℤ := fun n ↦ (n 0, n 1)
  have hinj : Set.InjOn pair s := fun a _ b _ h ↦ by
    simp only [pair, Prod.mk.injEq] at h
    funext i
    fin_cases i
    exacts [h.1, h.2]
  have hsub : s.image pair ⊆ s.image (· 0) ×ˢ s.image (· 1) := by
    intro p hp
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    exact mem_product.mpr ⟨mem_image_of_mem _ hn, mem_image_of_mem _ hn⟩
  calc ∑ n ∈ s, (‖n‖ ^ k)⁻¹ ≤ ∑ n ∈ s, auxDef_10149 (n 0) * auxDef_10149 (n 1) :=
        sum_le_sum fun n _ ↦ aux_sym_7588 n hk
    _ = ∑ p ∈ s.image pair, auxDef_10149 p.1 * auxDef_10149 p.2 := 
        (sum_image (f := fun p : ℤ × ℤ ↦ auxDef_10149 p.1 * auxDef_10149 p.2) hinj).symm
    _ ≤ ∑ p ∈ s.image (· 0) ×ˢ s.image (· 1), auxDef_10149 p.1 * auxDef_10149 p.2 :=
        sum_le_sum_of_subset_of_nonneg hsub fun p _ _ ↦
          mul_nonneg (aux_sym_6618 _) (aux_sym_6618 _)
    _ = (∑ a ∈ s.image (· 0), auxDef_10149 a) * ∑ b ∈ s.image (· 1), auxDef_10149 b := by
        rw [sum_product, sum_mul_sum]
    _ ≤ 5 * 5 := mul_le_mul (sum_le_of_finset_lem_52 _) (sum_le_of_finset_lem_52 _)
        (sum_nonneg fun a _ ↦ aux_sym_6618 a) (by norm_num)
    _ = 25 := by norm_num

end AuxNs3019.AuxNs4284
