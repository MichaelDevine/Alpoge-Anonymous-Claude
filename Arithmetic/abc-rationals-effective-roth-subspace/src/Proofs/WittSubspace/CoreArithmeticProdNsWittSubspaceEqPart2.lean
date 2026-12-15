import Proofs.WittSubspace.CoreArithmeticProdNsFinPlaceLePart2
section

noncomputable section
namespace ExplicitBounds.WittSubspaceNs696.CoreArithmeticProdNs
open _root_.NumberField Matrix

variable {K : Type} [Field K] [NumberField K] {n : ℕ}

omit [NumberField K] in
theorem witt_subspace_eq_zero_lem_56 {R k : ℕ} {L : Fin R → Fin n → K} {om matrix_linear_mem_lem_1432 : Fin (n.choose k) → K} :
    matrix_linear_mem_lem_1432 ∈ submoduleDef_86 L om ↔
      ∀ J : Fin k → Fin R, submoduleDef_114 L J ⬝ᵥ om = 0 → submoduleDef_114 L J ⬝ᵥ matrix_linear_mem_lem_1432 = 0 := Iff.rfl

theorem witt_subspace_prop_of_inf_place_fin_place_lem_6 {G : Type} [Fintype G] [DecidableEq G]
    (h_step_hyp_1028 : InfinitePlace K → G) (T : Finset (FinitePlace K)) (diffOnDiffProdDef : FinitePlace K → G)
    (u₁ v₁ : InfinitePlace K → ℝ) (tensorLiouvilleDef_56 v₂ : FinitePlace K → ℝ) {q : ℝ}
    (h : ∀ γ : G, (∏ w ∈ Finset.univ.filter (fun w => h_step_hyp_1028 w = γ), u₁ w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => diffOnDiffProdDef v = γ), tensorLiouvilleDef_56 v ≤
      ((∏ w ∈ Finset.univ.filter (fun w => h_step_hyp_1028 w = γ), v₁ w ^ w.mult) *
        ∏ v ∈ T.filter (fun v => diffOnDiffProdDef v = γ), v₂ v) * q)
    (hu₁ : ∀ w, 0 ≤ u₁ w) (hu₂ : ∀ v, 0 ≤ tensorLiouvilleDef_56 v) :
    (∏ w, u₁ w ^ w.mult) * ∏ v ∈ T, tensorLiouvilleDef_56 v ≤
      ((∏ w, v₁ w ^ w.mult) * ∏ v ∈ T, v₂ v) * q ^ Fintype.card G := by
  calc (∏ w, u₁ w ^ w.mult) * ∏ v ∈ T, tensorLiouvilleDef_56 v
      = ∏ γ : G, ((∏ w ∈ Finset.univ.filter (fun w => h_step_hyp_1028 w = γ), u₁ w ^ w.mult) *
          ∏ v ∈ T.filter (fun v => diffOnDiffProdDef v = γ), tensorLiouvilleDef_56 v) := by
        rw [Finset.prod_mul_distrib, Finset.prod_fiberwise, Finset.prod_fiberwise]
    _ ≤ ∏ γ : G, (((∏ w ∈ Finset.univ.filter (fun w => h_step_hyp_1028 w = γ), v₁ w ^ w.mult) *
          ∏ v ∈ T.filter (fun v => diffOnDiffProdDef v = γ), v₂ v) * q) :=
        Finset.prod_le_prod₀ (fun γ _ => mul_nonneg
          (Finset.prod_nonneg fun w _ => pow_nonneg (hu₁ w) _)
          (Finset.prod_nonneg fun v _ => hu₂ v)) fun γ _ => h γ
    _ = ((∏ w, v₁ w ^ w.mult) * ∏ v ∈ T, v₂ v) * q ^ Fintype.card G := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_fiberwise,
          Finset.prod_fiberwise, Finset.prod_const, Finset.card_univ]

theorem prod_le_of_mono_lem_2 {k : ℕ} {lam : Fin n → ℝ} (val_fld_4140 : ∀ j, 0 < lam j) (hmono : Monotone lam)
    (hk : k < n) (schemes_curves_mem_lem_272 : 1 ≤ k) {I : Fin (n.choose k)} (hI : I ≠ matrixLinearDef_1152 n k hk.le) :
    (∏ b : Fin k, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩ ≤
      (∏ b, lam (matrixDef_912 n k I b)) * lam ⟨k - 1, by omega⟩ := by
  set last : Fin k := ⟨k - 1, by omega⟩ with hlast
  rw [← Finset.mul_prod_erase _ (fun b => lam (Fin.castLE hk.le b)) (Finset.mem_univ last),
    ← Finset.mul_prod_erase _ (fun b => lam (matrixDef_912 n k I b)) (Finset.mem_univ last)]
  have h1 : ∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b) ≤
      ∏ b ∈ Finset.univ.erase last, lam (matrixDef_912 n k I b) :=
    Finset.prod_le_prod₀ (fun b _ => (val_fld_4140 _).le) fun b _ =>
      hmono (Fin.le_def.mpr (by simpa using matrix_linear_le_lem_762 (matrix_linear_le_lem_1092 I) b))
  have h2 : lam ⟨k, hk⟩ ≤ lam (matrixDef_912 n k I last) :=
    hmono (Fin.le_def.mpr (matrix_linear_le_lem_400 hk.le schemes_curves_mem_lem_272 hI))
  have h3 : Fin.castLE hk.le last = ⟨k - 1, by omega⟩ := Fin.ext rfl
  rw [h3]
  calc lam ⟨k - 1, by omega⟩ * (∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b)) *
        lam ⟨k, hk⟩
      = lam ⟨k - 1, by omega⟩ *
          ((∏ b ∈ Finset.univ.erase last, lam (Fin.castLE hk.le b)) * lam ⟨k, hk⟩) := by ring
    _ ≤ lam ⟨k - 1, by omega⟩ *
          ((∏ b ∈ Finset.univ.erase last, lam (matrixDef_912 n k I b)) * lam (matrixDef_912 n k I last)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (val_fld_4140 _).le
          (Finset.prod_nonneg fun b _ => (val_fld_4140 _).le)) (val_fld_4140 _).le
    _ = _ := by ring

theorem log_abs_le_lem_12 (n k : ℕ) : Real.log (n.choose k : ℝ) ≤ n := by
  rcases Nat.eq_zero_or_pos (n.choose k) with h | h
  · rw [h, Nat.cast_zero, Real.log_zero]
    exact Nat.cast_nonneg n
  · calc Real.log (n.choose k : ℝ) ≤ Real.log ((2 : ℝ) ^ n) :=
          Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast Nat.choose_le_two_pow n k)
      _ = n * Real.log 2 := Real.log_pow _ _
      _ ≤ n * 1 := mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (Nat.cast_nonneg n)
      _ = n := mul_one _

theorem log_le_lem_592 (m : ℕ) : Real.log (m.factorial : ℝ) ≤ m * Real.log m := by
  rw [← Real.log_pow]
  exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos m)
    (by exact_mod_cast Nat.factorial_le_pow m)

theorem log_le_lem_1118 (m : ℕ) : Real.log (m.factorial : ℝ) ≤ (m : ℝ) ^ 2 :=
  (log_le_lem_592 m).trans (by
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Real.log_le_self (Nat.cast_nonneg m)) (Nat.cast_nonneg m))

theorem prod_mem_of_inf_place_fin_place_lem {k : ℕ} (T : Finset (FinitePlace K))
    (p₁ p₂ p₃ P : InfinitePlace K → ℝ) (q₁ q₂ q₃ Q : FinitePlace K → ℝ)
    (hp₁ : ∀ w, 0 ≤ p₁ w) (hp₂ : ∀ w, 0 ≤ p₂ w) (hp₃ : ∀ w, 0 ≤ p₃ w)
    (hq₁ : ∀ v, 0 ≤ q₁ v) (hq₂ : ∀ v, 0 ≤ q₂ v) (h_le_hyp_5302 : ∀ v, 0 ≤ q₃ v)
    (hP : ∀ w, p₁ w ^ k * p₂ w * p₃ w ≤ P w) (hQ : ∀ v ∈ T, q₁ v ^ k * q₂ v * q₃ v ≤ Q v) :
    ((∏ w, p₁ w ^ w.mult) * ∏ v ∈ T, q₁ v) ^ k * ((∏ w, p₂ w ^ w.mult) * ∏ v ∈ T, q₂ v) *
      ((∏ w, p₃ w ^ w.mult) * ∏ v ∈ T, q₃ v) ≤ (∏ w, P w ^ w.mult) * ∏ v ∈ T, Q v := by
  have hw : ∀ w, 0 ≤ p₁ w ^ k * p₂ w * p₃ w := fun w =>
    mul_nonneg (mul_nonneg (pow_nonneg (hp₁ w) _) (hp₂ w)) (hp₃ w)
  have core_arithmetic_eq_lem_15176 : ∀ v, 0 ≤ q₁ v ^ k * q₂ v * q₃ v := fun v =>
    mul_nonneg (mul_nonneg (pow_nonneg (hq₁ v) _) (hq₂ v)) (h_le_hyp_5302 v)
  have e : ((∏ w, p₁ w ^ w.mult) * ∏ v ∈ T, q₁ v) ^ k * ((∏ w, p₂ w ^ w.mult) * ∏ v ∈ T, q₂ v) *
      ((∏ w, p₃ w ^ w.mult) * ∏ v ∈ T, q₃ v) =
      (∏ w, (p₁ w ^ k * p₂ w * p₃ w) ^ w.mult) * ∏ v ∈ T, (q₁ v ^ k * q₂ v * q₃ v) := by
    simp only [mul_pow, Finset.prod_mul_distrib, ← Finset.prod_pow]
    have h : ∀ w : InfinitePlace K, (p₁ w ^ w.mult) ^ k = (p₁ w ^ k) ^ w.mult :=
      fun w => pow_right_comm _ _ _
    simp only [h]
    ring
  rw [e]
  exact mul_le_mul
    (Finset.prod_le_prod₀ (fun w _ => pow_nonneg (hw w) _) fun w _ =>
      pow_le_pow_left₀ (hw w) (hP w) _)
    (Finset.prod_le_prod₀ (fun v _ => core_arithmetic_eq_lem_15176 v) hQ) (Finset.prod_nonneg fun v _ => core_arithmetic_eq_lem_15176 v)
    (Finset.prod_nonneg fun w _ => pow_nonneg ((hw w).trans (hP w)) _)

theorem witt_subspace_prop_lem_114 {k d R₁ R₂ : ℕ} {relativeLogHeight h_step_hyp_46880 Θ Δ D CoreArithmeticNs1612 AbelianHeightsNs314 ρ h_step_hyp_51520 M c₂ MatrixLinearNs1998 abelian_heights_eq_lem_3072 : ℝ}
    (h_sum_mem_hyp_86 : 0 < relativeLogHeight) (h_le_hyp_7016 : 0 < abelian_heights_eq_lem_3072) (h_le_hyp_8244 : 0 < CoreArithmeticNs1612) (h_step_hyp_16512 : 0 < AbelianHeightsNs314) (h_lt_hyp_894 : 0 ≤ ρ)
    (h_step_hyp_7808 : 0 ≤ h_step_hyp_51520) (prop_fld_1538 : 0 < M) (hc₂ : 0 < c₂) (h_eq_hyp_7304 : 0 < MatrixLinearNs1998) (h_le_hyp_6660 : 0 ≤ Θ) (hD0 : 0 ≤ D)
    (hrel : relativeLogHeight ≤ h_step_hyp_46880) (hΘ : h_step_hyp_46880 ≤ Θ * (c₂ ^ d * relativeLogHeight) ^ R₁) (hΔ : 1 ≤ Δ)
    (hD : 1 ≤ D * (MatrixLinearNs1998 ^ d) ^ R₂) (h_eq_hyp_1326 : D ^ k * Δ * Θ ≤ CoreArithmeticNs1612 ^ d * AbelianHeightsNs314 ^ d * ρ ^ d * h_step_hyp_51520 ^ k)
    (hM : h_step_hyp_51520 ≤ M) (hρ : ρ * abelian_heights_eq_lem_3072 ≤ 1) :
    Real.log relativeLogHeight + d * Real.log abelian_heights_eq_lem_3072 ≤ d * Real.log CoreArithmeticNs1612 + d * Real.log AbelianHeightsNs314 + k * Real.log M +
      R₁ * (d * Real.log c₂ + Real.log relativeLogHeight) + k * (R₂ * (d * Real.log MatrixLinearNs1998)) := by
  have hq₁ : 0 < (c₂ ^ d * relativeLogHeight) ^ R₁ := by positivity
  have hq₂ : 0 < (MatrixLinearNs1998 ^ d) ^ R₂ := by positivity
  have h1 : relativeLogHeight ≤ (D ^ k * Δ * Θ) * (c₂ ^ d * relativeLogHeight) ^ R₁ * ((MatrixLinearNs1998 ^ d) ^ R₂) ^ k := by
    have matrix_linear_le_lem_796 : (1 : ℝ) ≤ Δ * (D * (MatrixLinearNs1998 ^ d) ^ R₂) ^ k :=
      one_le_mul_of_one_le_of_one_le hΔ (one_le_pow₀ hD)
    calc relativeLogHeight ≤ Θ * (c₂ ^ d * relativeLogHeight) ^ R₁ := hrel.trans hΘ
      _ ≤ Θ * (c₂ ^ d * relativeLogHeight) ^ R₁ * (Δ * (D * (MatrixLinearNs1998 ^ d) ^ R₂) ^ k) :=
        le_mul_of_one_le_right (mul_nonneg h_le_hyp_6660 hq₁.le) matrix_linear_le_lem_796
      _ = _ := by ring
  have h2 : relativeLogHeight ≤ (CoreArithmeticNs1612 ^ d * AbelianHeightsNs314 ^ d * ρ ^ d * M ^ k) * (c₂ ^ d * relativeLogHeight) ^ R₁ *
      ((MatrixLinearNs1998 ^ d) ^ R₂) ^ k := by
    refine h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (h_eq_hyp_1326.trans ?_) hq₁.le) (by positivity))
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h_step_hyp_7808 hM k) (by positivity)
  have h3 : relativeLogHeight * abelian_heights_eq_lem_3072 ^ d ≤
      CoreArithmeticNs1612 ^ d * AbelianHeightsNs314 ^ d * M ^ k * (c₂ ^ d * relativeLogHeight) ^ R₁ * ((MatrixLinearNs1998 ^ d) ^ R₂) ^ k := by
    calc relativeLogHeight * abelian_heights_eq_lem_3072 ^ d ≤ (CoreArithmeticNs1612 ^ d * AbelianHeightsNs314 ^ d * ρ ^ d * M ^ k) * (c₂ ^ d * relativeLogHeight) ^ R₁ *
          ((MatrixLinearNs1998 ^ d) ^ R₂) ^ k * abelian_heights_eq_lem_3072 ^ d := mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (CoreArithmeticNs1612 ^ d * AbelianHeightsNs314 ^ d * M ^ k * (c₂ ^ d * relativeLogHeight) ^ R₁ * ((MatrixLinearNs1998 ^ d) ^ R₂) ^ k) *
          (ρ * abelian_heights_eq_lem_3072) ^ d := by ring
      _ ≤ (CoreArithmeticNs1612 ^ d * AbelianHeightsNs314 ^ d * M ^ k * (c₂ ^ d * relativeLogHeight) ^ R₁ * ((MatrixLinearNs1998 ^ d) ^ R₂) ^ k) * 1 :=
          mul_le_mul_of_nonneg_left (pow_le_one₀ (mul_nonneg h_lt_hyp_894 h_le_hyp_7016.le) hρ) (by positivity)
      _ = _ := mul_one _
  have h4 := Real.log_le_log (by positivity) h3
  rw [Real.log_mul (by positivity : relativeLogHeight ≠ 0) (by positivity : abelian_heights_eq_lem_3072 ^ d ≠ 0),
    Real.log_mul (by positivity : CoreArithmeticNs1612 ^ d * AbelianHeightsNs314 ^ d * M ^ k * (c₂ ^ d * relativeLogHeight) ^ R₁ ≠ 0)
      (by positivity : ((MatrixLinearNs1998 ^ d) ^ R₂) ^ k ≠ 0),
    Real.log_mul (by positivity : CoreArithmeticNs1612 ^ d * AbelianHeightsNs314 ^ d * M ^ k ≠ 0)
      (by positivity : (c₂ ^ d * relativeLogHeight) ^ R₁ ≠ 0),
    Real.log_mul (by positivity : CoreArithmeticNs1612 ^ d * AbelianHeightsNs314 ^ d ≠ 0) (by positivity : M ^ k ≠ 0),
    Real.log_mul (by positivity : CoreArithmeticNs1612 ^ d ≠ 0) (by positivity : AbelianHeightsNs314 ^ d ≠ 0)] at h4
  simp only [Real.log_pow] at h4
  rw [Real.log_mul (by positivity : c₂ ^ d ≠ 0) (by positivity : relativeLogHeight ≠ 0), Real.log_pow] at h4
  linarith

theorem log_exp_le_lem_40 {n k R : ℕ} (hk : k ≤ n) (hR : 1 ≤ R) {h₁ : ℝ} (hh₁ : 0 ≤ h₁) :
    Real.log ((n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
        Real.exp h₁ ^ k) +
      Real.log (((n.choose k - 1).factorial : ℝ) *
        ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1)) +
      (R : ℝ) ^ k * Real.log ((n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k)) +
      k * ((R : ℝ) ^ n * Real.log ((n.factorial : ℝ) * Real.exp h₁ ^ n)) ≤
    16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 * (1 + h₁) := by
  have hN : (0 : ℝ) < n.choose k := by exact_mod_cast Nat.choose_pos hk
  have hkf : (0 : ℝ) < k.factorial := by exact_mod_cast Nat.factorial_pos k
  have submodule_le_lem_172 : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have h_step_hyp_60142 : (0 : ℝ) < (n.choose k - 1).factorial := by exact_mod_cast Nat.factorial_pos _
  have he : (0 : ℝ) < Real.exp h₁ := Real.exp_pos h₁
  have e1 : Real.log ((n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 * (n.factorial : ℝ) ^ k *
      Real.exp h₁ ^ k) = 2 * Real.log (n.choose k) + 3 * Real.log k.factorial +
        k * Real.log n.factorial + k * h₁ := by
    rw [Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 *
        (n.factorial : ℝ) ^ k ≠ 0) (by positivity : Real.exp h₁ ^ k ≠ 0),
      Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 * (k.factorial : ℝ) ^ 3 ≠ 0)
        (by positivity : (n.factorial : ℝ) ^ k ≠ 0),
      Real.log_mul (by positivity : (n.choose k : ℝ) ^ 2 ≠ 0)
        (by positivity : (k.factorial : ℝ) ^ 3 ≠ 0)]
    simp only [Real.log_pow, Real.log_exp, Nat.cast_ofNat]
  have e2 : Real.log (((n.choose k - 1).factorial : ℝ) *
      ((k.factorial : ℝ) * Real.exp h₁ ^ k) ^ (n.choose k - 1)) =
      Real.log (n.choose k - 1).factorial +
        ((n.choose k - 1 : ℕ) : ℝ) * (Real.log k.factorial + k * h₁) := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  have matrix_linear_eq_lem_9940 : Real.log ((n.choose k : ℝ) * ((k.factorial : ℝ) * Real.exp h₁ ^ k)) =
      Real.log (n.choose k) + Real.log k.factorial + k * h₁ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_exp]
    ring
  have matrix_linear_eq_lem_662 : Real.log ((n.factorial : ℝ) * Real.exp h₁ ^ n) = Real.log n.factorial + n * h₁ := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_exp]
  rw [e1, e2, matrix_linear_eq_lem_9940, matrix_linear_eq_lem_662]
  have ha0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
  have hr1 : (1 : ℝ) ≤ (R : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast hR)
  have f1 : Real.log (n.choose k) ≤ n := log_abs_le_lem_12 n k
  have h_log_le_hyp_674 : 0 ≤ Real.log (n.choose k) := Real.log_natCast_nonneg _
  have linear_recurrence_eq_lem_228 : Real.log n.factorial ≤ (n : ℝ) ^ 2 := log_le_lem_1118 n
  have h_log_le_hyp_36 : 0 ≤ Real.log n.factorial := Real.log_natCast_nonneg _
  have f2 : Real.log k.factorial ≤ (n : ℝ) ^ 2 :=
    (Real.log_le_log hkf (by exact_mod_cast Nat.factorial_le hk)).trans linear_recurrence_eq_lem_228
  have h_log_le_hyp_206 : 0 ≤ Real.log k.factorial := Real.log_natCast_nonneg _
  have linear_recurrence_eq_lem_360 : ((n.choose k - 1 : ℕ) : ℝ) ≤ 2 ^ n := by
    exact_mod_cast (Nat.sub_le _ _).trans (Nat.choose_le_two_pow n k)
  have h_log_le_hyp_546 : Real.log ((n.choose k - 1 : ℕ) : ℝ) ≤ n := by
    rcases Nat.eq_zero_or_pos (n.choose k - 1) with h0 | hpos
    · rw [h0, Nat.cast_zero, Real.log_zero]
      exact ha0
    · exact (Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast Nat.sub_le _ _)).trans f1
  have linear_recurrence_eq_lem_836 : Real.log (n.choose k - 1).factorial ≤ 2 ^ n * n :=
    (log_le_lem_592 _).trans (mul_le_mul linear_recurrence_eq_lem_360 h_log_le_hyp_546 (Real.log_natCast_nonneg _) (by linarith))
  have linear_recurrence_iff_lem_14 : (k : ℝ) ≤ n := by exact_mod_cast hk
  have matrix_linear_eq_zero_lem_944 : (R : ℝ) ^ k ≤ (R : ℝ) ^ n := pow_le_pow_right₀ (by exact_mod_cast hR) hk
  have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have mvpoly_poly_eq_lem_1986 : (k : ℝ) * Real.log n.factorial ≤ n * (n : ℝ) ^ 2 := mul_le_mul linear_recurrence_iff_lem_14 linear_recurrence_eq_lem_228 h_log_le_hyp_36 ha0
  have polynomial_rings_eq_lem_4406 : (k : ℝ) * h₁ ≤ n * h₁ := mul_le_mul_of_nonneg_right linear_recurrence_iff_lem_14 hh₁
  have polynomial_rings_eq_lem_3516 : ((n.choose k - 1 : ℕ) : ℝ) * (Real.log k.factorial + k * h₁) ≤
      2 ^ n * ((n : ℝ) ^ 2 + n * h₁) :=
    mul_le_mul linear_recurrence_eq_lem_360 (add_le_add f2 polynomial_rings_eq_lem_4406) (add_nonneg h_log_le_hyp_206 (mul_nonneg core_arithmetic_exists_lem_758 hh₁)) (by linarith)
  have polynomial_rings_exists_lem_690 : (R : ℝ) ^ k * (Real.log (n.choose k) + Real.log k.factorial + k * h₁) ≤
      (R : ℝ) ^ n * (n + (n : ℝ) ^ 2 + n * h₁) :=
    mul_le_mul matrix_linear_eq_zero_lem_944 (add_le_add (add_le_add f1 f2) polynomial_rings_eq_lem_4406)
      (add_nonneg (add_nonneg h_log_le_hyp_674 h_log_le_hyp_206) (mul_nonneg core_arithmetic_exists_lem_758 hh₁)) (by linarith)
  have core_arithmetic_le_lem_4402 : (k : ℝ) * ((R : ℝ) ^ n * (Real.log n.factorial + n * h₁)) ≤
      n * ((R : ℝ) ^ n * ((n : ℝ) ^ 2 + n * h₁)) :=
    mul_le_mul linear_recurrence_iff_lem_14 (mul_le_mul_of_nonneg_left (add_le_add linear_recurrence_eq_lem_228 le_rfl) (by linarith))
      (mul_nonneg (by linarith) (add_nonneg h_log_le_hyp_36 (mul_nonneg ha0 hh₁))) ha0
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 := ⟨_, rfl⟩
  have key : ∀ x y z : ℝ, 0 ≤ x → x ≤ (R : ℝ) ^ n + 1 → 0 ≤ y → y ≤ 2 ^ n → 0 ≤ z →
      z ≤ ((n : ℝ) + 1) ^ 3 → x * y * z ≤ P := fun x y z hx hxr hy polynomial_rings_le_lem_1006 hz hza => by
    rw [hP]
    exact mul_le_mul (mul_le_mul hxr polynomial_rings_le_lem_1006 hy (by linarith)) hza hz (by positivity)
  have matrix_linear_mem_lem_1776 : (n : ℝ) ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith
  have matrix_linear_ne_zero_lem_38 : (n : ℝ) ^ 2 ≤ ((n : ℝ) + 1) ^ 3 := by nlinarith
  have matrix_linear_mem_lem_616 : (n : ℝ) ^ 3 ≤ ((n : ℝ) + 1) ^ 3 := pow_le_pow_left₀ ha0 (by linarith) 3
  have m1 := key 1 1 n zero_le_one (by linarith) zero_le_one core_arithmetic_eq_lem_1284 ha0 matrix_linear_mem_lem_1776
  have log_sum_prod_exists_lem := key 1 1 ((n : ℝ) ^ 2) zero_le_one (by linarith) zero_le_one core_arithmetic_eq_lem_1284 (by positivity) matrix_linear_ne_zero_lem_38
  have abelian_heights_eq_lem_2914 := key 1 1 ((n : ℝ) ^ 3) zero_le_one (by linarith) zero_le_one core_arithmetic_eq_lem_1284 (by positivity) matrix_linear_mem_lem_616
  have val_fld_1812 := key 1 (2 ^ n) n zero_le_one (by linarith) (by linarith) le_rfl ha0 matrix_linear_mem_lem_1776
  have val_fld_5106 := key 1 (2 ^ n) ((n : ℝ) ^ 2) zero_le_one (by linarith) (by linarith) le_rfl
    (by positivity) matrix_linear_ne_zero_lem_38
  have val_fld_2816 := key ((R : ℝ) ^ n) 1 n (by linarith) (by linarith) zero_le_one core_arithmetic_eq_lem_1284 ha0 matrix_linear_mem_lem_1776
  have val_fld_4138 := key ((R : ℝ) ^ n) 1 ((n : ℝ) ^ 2) (by linarith) (by linarith) zero_le_one core_arithmetic_eq_lem_1284
    (by positivity) matrix_linear_ne_zero_lem_38
  have val_fld_5732 := key ((R : ℝ) ^ n) 1 ((n : ℝ) ^ 3) (by linarith) (by linarith) zero_le_one core_arithmetic_eq_lem_1284
    (by positivity) matrix_linear_mem_lem_616
  have hm1 := mul_le_mul_of_nonneg_right m1 hh₁
  have h_le_hyp_3382 := mul_le_mul_of_nonneg_right val_fld_1812 hh₁
  have h_le_hyp_12986 := mul_le_mul_of_nonneg_right val_fld_2816 hh₁
  have h_le_hyp_5024 := mul_le_mul_of_nonneg_right val_fld_4138 hh₁
  have hgoal : 16 * ((R : ℝ) ^ n + 1) * 2 ^ n * ((n : ℝ) + 1) ^ 3 * (1 + h₁) =
      16 * P * (1 + h₁) := by
    rw [hP]
    ring
  have hP0 : 0 ≤ P := by rw [hP]; positivity
  have h_step_hyp_40060 : 0 ≤ P * h₁ := mul_nonneg hP0 hh₁
  rw [hgoal]
  linarith [hP0, h_step_hyp_40060, hm1, h_le_hyp_3382, h_le_hyp_12986, h_le_hyp_5024, m1, log_sum_prod_exists_lem, abelian_heights_eq_lem_2914, val_fld_1812, val_fld_5106, val_fld_2816, val_fld_4138, val_fld_5732, mvpoly_poly_eq_lem_1986, polynomial_rings_eq_lem_4406, polynomial_rings_eq_lem_3516, polynomial_rings_exists_lem_690, core_arithmetic_le_lem_4402, linear_recurrence_eq_lem_836]

end ExplicitBounds.WittSubspaceNs696.CoreArithmeticProdNs
