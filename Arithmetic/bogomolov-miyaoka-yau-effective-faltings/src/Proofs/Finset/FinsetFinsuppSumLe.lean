import Proofs.Valuation.ValuationFinrankSubmodule4
import Proofs.Submodule.SubmoduleLocalRingAlgHom

noncomputable section

namespace aux_sym_5167.AuxNs6291.Height

open Module

namespace FinsetFinsuppNs

theorem aux_le_lem_9517 (d a : ℕ → ℝ) {k J : ℕ} (h_step_27728 : k ≤ J) (h1 : ∀ j < k, d j - d (j + 1) ≤ a j)
    (h2 : ∀ j, d j - d (j + 1) ≤ 0) : d 0 - d J ≤ ∑ j ∈ Finset.range k, a j := by
  have e := Finset.sum_range_sub' d J
  rw [← Finset.sum_range_add_sum_Ico _ h_step_27728] at e
  have hA : ∑ j ∈ Finset.range k, (d j - d (j + 1)) ≤ ∑ j ∈ Finset.range k, a j :=
    Finset.sum_le_sum fun j hj => h1 j (Finset.mem_range.1 hj)
  have hB : ∑ j ∈ Finset.Ico k J, (d j - d (j + 1)) ≤ 0 := Finset.sum_nonpos fun j _ => h2 j
  linarith

theorem finset_sum_eq_lem_100 (n : ℝ) (k : ℕ) : ∑ j ∈ Finset.range k, (n + j) = k * n + k * (k - 1) / 2 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring

theorem aux_le_lem_5283 {la aux_sym_5702 h g : ℝ}
    (H : ∀ m : ℕ, 1 ≤ m → la + ((m : ℝ) + 1) * m / 2 * aux_sym_5702 ≤ h * (g * m * ((2 * g - 2) * m - 1))) :
    aux_sym_5702 ≤ 4 * g * (g - 1) * h := by
  by_contra hlt
  rw [not_le] at hlt
  have hδ : 0 < aux_sym_5702 / 2 - 2 * g * (g - 1) * h := by linarith
  obtain ⟨m, hm⟩ := exists_nat_gt ((|aux_sym_5702 / 2 + h * g| + |la|) / (aux_sym_5702 / 2 - 2 * g * (g - 1) * h) + 1)
  have hq : 0 ≤ (|aux_sym_5702 / 2 + h * g| + |la|) / (aux_sym_5702 / 2 - 2 * g * (g - 1) * h) := by positivity
  have hm1 : (1 : ℝ) ≤ m := by linarith
  have h_step_39971 : |aux_sym_5702 / 2 + h * g| + |la| < m * (aux_sym_5702 / 2 - 2 * g * (g - 1) * h) := by
    have := (div_lt_iff₀ hδ).1 (by linarith : (|aux_sym_5702 / 2 + h * g| + |la|) / (aux_sym_5702 / 2 - 2 * g * (g - 1) * h) < m)
    linarith
  have key := H m (by exact_mod_cast hm1)
  have h1 : -(m * (aux_sym_5702 / 2 + h * g)) ≤ m * |aux_sym_5702 / 2 + h * g| := by
    nlinarith [neg_le_abs (aux_sym_5702 / 2 + h * g)]
  have h2 : |la| ≤ m * |la| := by nlinarith [abs_nonneg la]
  have h3 : m * (|aux_sym_5702 / 2 + h * g| + |la|) < m * (m * (aux_sym_5702 / 2 - 2 * g * (g - 1) * h)) :=
    mul_lt_mul_of_pos_left h_step_39971 (by linarith)
  nlinarith [neg_le_abs la]

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F] [AuxNs699 Ω F] {t : Ω}

theorem finsupp_eq_lem_123 (X : Frame Ω F) (hK : auxDef_6064) (n j : ℤ) (x : aux_sym_9762 Ω F) :
    (n • X.K + -Finsupp.single x j).aux_sym_377 = n * (2 * aux_sym_2928 Ω F - 2) - j := by
  rw [AuxNs84.aux_lem_25787, AuxNs84.aux_eq_lem_6122, AuxNs84.aux_lem_9692, hK Ω F X]
  simp [AuxNs84.aux_sym_377, Finsupp.sum_single_index]
  ring

theorem aux_sym_6751 (aux_sym_7773 : AuxNs2638) (X : Frame Ω F) (x : aux_sym_9762 Ω F) (n : ℤ) (j : ℕ)
    (hj : 2 * (aux_sym_2928 Ω F : ℤ) ≤ n * (2 * aux_sym_2928 Ω F - 2) - j) :
    X.R n (-Finsupp.single x ((j : ℤ) + 1)) ≠ X.R n (-Finsupp.single x (j : ℤ)) := by
  intro heq
  have h := aux_sym_7773.fld_2718 Ω F (n • X.K + -Finsupp.single x (j : ℤ)) x
    (by rw [finsupp_eq_lem_123 X aux_sym_7773.fld_1093]; exact hj)
  have e : n • X.K + -Finsupp.single x (j : ℤ) - Finsupp.single x 1 =
      n • X.K + -Finsupp.single x ((j : ℤ) + 1) := by
    rw [Finsupp.single_add]; abel
  rw [e] at h
  change aux_sym_2217 Ω _ = aux_sym_2217 Ω _ at heq
  rw [heq] at h
  omega

theorem finsupp_eq_zero_lem_5 (aux_sym_7773 : AuxNs2638) (h_step_50081 : finrankSubmoduleNnrealDef) (hB : AuxNs311 L t) (C : AuxNs409 L F t) {n : ℤ}
    (aux_sym_1012 : AuxNs1126 (C.ν n) (C.X.R n 0)) (x : aux_sym_9762 Ω F) (J : ℕ)
    (aux_sym_5952 : n * (2 * aux_sym_2928 Ω F - 2) < J) : aux_sym_92 C n (Finsupp.single x (J : ℤ)) = 0 := by
  have h0 : C.X.R n (-Finsupp.single x (J : ℤ)) = ⊥ := by
    show aux_sym_2217 Ω (n • C.X.K + -Finsupp.single x (J : ℤ)) = ⊥
    exact aux_sym_7773.fld_544 Ω F _ (by rw [finsupp_eq_lem_123 C.X aux_sym_7773.fld_1093]; linarith)
  unfold aux_sym_92
  rw [h0]
  exact (h_step_50081 L Ω t hB F (C.ν n) (C.X.R n 0) 0 aux_sym_1012).1

end FinsetFinsuppNs

open FinsetFinsuppNs in
theorem aux_lem_7107 : auxDef_3885 := by
  intro aux_sym_7773 aux_sym_7152 h_step_32728 h_step_50081 hSU L Ω F _ _ _ _ _ _ t hB hg C x h hx hh
  apply aux_le_lem_5283 (la := C.la)
  intro m hm
  obtain ⟨n, hn⟩ : ∃ n : ℤ, n = m + 1 := ⟨_, rfl⟩
  have hn2 : (2 : ℤ) ≤ n := by omega
  have aux_sym_1012 := (aux_sym_7152 L Ω F t hB hg C n hn2).1
  have h_step_19057 := (h_step_32728 L Ω F t hB hg C).2.2 n hn2
  have hg1 : (2 : ℤ) ≤ aux_sym_2928 Ω F := by exact_mod_cast hg
  have hm1 : (1 : ℤ) ≤ m := by exact_mod_cast hm
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (k : ℤ) = 2 * ((aux_sym_2928 Ω F : ℤ) - 1) * m - 1 :=
    ⟨_, Int.toNat_of_nonneg (by nlinarith)⟩
  have aux_sym_5024 : ∀ j : ℕ, C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) ≠ C.X.R n (-Finsupp.single x (j : ℤ)) →
      aux_sym_92 C n (Finsupp.single x (j : ℤ)) - aux_sym_92 C n (Finsupp.single x ((j : ℤ) + 1)) ≤ ((n : ℝ) + j) * h :=
    fun j hj => hSU L Ω F t hB hg C x h hx n hn2 j hj
  have h_step_43154 := aux_le_lem_9517 (fun j : ℕ => aux_sym_92 C n (Finsupp.single x (j : ℤ))) (fun j => ((n : ℝ) + j) * h)
    (k := k) (J := k + 2 * aux_sym_2928 Ω F) (by omega)
    (fun j hj => by
      have hj' : (j : ℤ) + 1 ≤ k := by exact_mod_cast hj
      simpa using aux_sym_5024 j (aux_sym_6751 aux_sym_7773 C.X x n j (by rw [hn]; nlinarith)))
    (fun j => by
      by_cases he : C.X.R n (-Finsupp.single x ((j : ℤ) + 1)) = C.X.R n (-Finsupp.single x (j : ℤ))
      · simp only [aux_sym_92, Nat.cast_add, Nat.cast_one, he, sub_self, le_refl]
      · have hnj : (0 : ℝ) ≤ (n : ℝ) + j := by
          have : (0 : ℝ) ≤ n := by exact_mod_cast (by omega : (0 : ℤ) ≤ n)
          positivity
        simpa using (aux_sym_5024 j he).trans (mul_nonpos_of_nonneg_of_nonpos hnj hh))
  have h_step_54295 := finsupp_eq_zero_lem_5 aux_sym_7773 h_step_50081 hB C aux_sym_1012 x (k + 2 * aux_sym_2928 Ω F) (by push_cast; rw [hn]; nlinarith)
  simp only [Nat.cast_zero, Finsupp.single_zero] at h_step_43154
  rw [h_step_54295, ← Finset.sum_mul, finset_sum_eq_lem_100] at h_step_43154
  have aux_sym_6647 : aux_sym_92 C n 0 = aux_sym_2348 (C.ν n) (C.X.R n 0) := by simp [aux_sym_92]
  rw [aux_sym_6647, h_step_19057] at h_step_43154
  have hnR : (n : ℝ) = m + 1 := by rw [hn]; push_cast; ring
  have h_step_53081 : (k : ℝ) = 2 * ((aux_sym_2928 Ω F : ℝ) - 1) * m - 1 := by exact_mod_cast hk
  rw [hnR, h_step_53081] at h_step_43154
  nlinarith [h_step_43154]

end aux_sym_5167.AuxNs6291.Height
