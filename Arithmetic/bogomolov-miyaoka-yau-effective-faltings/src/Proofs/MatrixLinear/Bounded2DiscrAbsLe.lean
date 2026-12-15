import Proofs.WittSubspace.MatrixLinearNs1164FinrankAbsSum

noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2.MatrixLinearNs1164

variable {F : Type} [Field F] [NumberField F]

private theorem discr_abs_le_lem_26 : 0 ≤ discrFinrankLogDef_4 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem core_arithmetic_eq_zero_lem_56 : logHeightFinrankDef_2 (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [logHeightFinrankDef_2, h]

private theorem core_arithmetic_eq_zero_lem_582 : logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [logHeightFinrankDef_2, h]

private theorem finrank_exp_le_lem_14 (x : 𝓞 F) : house (x : F) ≤ Real.exp (logHeightFinrankDef_2 x) := by
  rw [logHeightFinrankDef_2, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem log_le_lem_598 {a : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (a : F) ≤ B) :
    logHeightFinrankDef_2 a ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hB h)

private theorem core_arithmetic_eq_lem_21908 {ι : Type} [Fintype ι] {r : ℕ} (h : Fintype.card ι + 1 ≤ 2 ^ r) :
    ∃ e : Option ι ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option ι ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩

private theorem abs_le_lem_928 (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (2 * d + 1) ≤ 8 * d := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := 2 * d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (2 * d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (2 * d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < 2 * d + 1 at h
  omega

theorem core_arithmetic_eq_lem_10134 : IsCoreArithmeticEqPred2740 := by
  intro hR h_finite_hyp_38 h_finite_hyp_74 reduced F _ _ n hn
  classical
  have hd : 1 ≤ finrank ℚ F := finrank_pos
  obtain ⟨δ, h_norm_le_hyp_60, prop_fld_1244, h_le_hyp_12518⟩ := ideal_exp_ne_zero_lem (F := F)
  set Δ : 𝓞 F := δ ^ n ^ 3 with h_step_hyp_61278
  have h_le_hyp_10234 : Δ ≠ 0 := pow_ne_zero _ prop_fld_1244
  have h_step_hyp_21900 : ∀ t : 𝓞 F, SumStruct134 n (Δ * t) := fun t => h_finite_hyp_38 F n δ t h_norm_le_hyp_60
  obtain ⟨k, β, abs_exists_lem_270, h_step_hyp_61230, h_step_hyp_57952, h_step_hyp_61750⟩ := log_exp_le_of_finrank_lem hR reduced n h_le_hyp_10234 h_step_hyp_21900
  set d := finrank ℚ F with h_diff_on_diff_hyp_6
  set l := discrFinrankLogDef_4 F with hl
  have h_ne_zero_hyp_608 : 0 ≤ l := discr_abs_le_lem_26
  set K : ℝ := (d : ℝ) ^ (Nat.clog 2 d + 3) with h_step_hyp_26958
  set H : ℝ := max 1 (house (Δ : F)) with hH
  set G : ℝ := 32 * K * Real.exp l * H with hG
  have core_arithmetic_eq_lem_3242 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hK : 1 ≤ K := one_le_pow₀ core_arithmetic_eq_lem_3242
  have h_le_hyp_1782 : 1 ≤ H := le_max_left _ _
  have hE : 1 ≤ Real.exp l := Real.one_le_exp h_ne_zero_hyp_608
  have h_exp_le_hyp_52 : 1 ≤ K * Real.exp l * H :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK hE) h_le_hyp_1782
  have val_fld_2938 : 1 ≤ G := by
    have : G = 32 * (K * Real.exp l * H) := by rw [hG]; ring
    linarith
  have hframe : 16 * d * finrankExpDef_4 F * house (Δ : F) ≤ G := by
    have h3 : (d : ℝ) ^ 3 ≤ K := pow_le_pow_right₀ core_arithmetic_eq_lem_3242 (by omega)
    calc 16 * (d : ℝ) * finrankExpDef_4 F * house (Δ : F) = 32 * (d : ℝ) ^ 3 * Real.exp l * house (Δ : F) := by
          rw [finrankExpDef_4]
          ring
      _ ≤ 32 * K * Real.exp l * H :=
          mul_le_mul (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le) (le_max_right _ _)
            (house_nonneg _) (by positivity)
  obtain ⟨matrixMatrixDef_114, hbf, h_step_hyp_52924⟩ := h_finite_hyp_74 F Δ G h_le_hyp_10234 hframe
  have h_step_hyp_34200 : ∀ i, SumStruct134 n (matrixMatrixDef_114 i) := fun i => by
    obtain ⟨t, ht⟩ := h_step_hyp_52924 i
    rw [ht]
    exact h_step_hyp_21900 t
  set x := Real.log (2 * G) with hx
  have hx0 : 0 ≤ x := Real.log_nonneg (by linarith)
  set r := Nat.clog 2 (2 * d + 1) with hr
  obtain ⟨e, he⟩ := core_arithmetic_eq_lem_21908 (ι := Fin d ⊕ Fin k) (r := r) (by
    have h1 := Nat.le_pow_clog (by norm_num : 1 < 2) (2 * d + 1)
    have h2 : k ≤ d := abs_exists_lem_270
    simp only [Fintype.card_sum, Fintype.card_fin]
    show d + k + 1 ≤ 2 ^ Nat.clog 2 (2 * d + 1)
    omega)
  set m : Option (Fin d ⊕ Fin k) → 𝓞 F := fun o => o.elim 1 (Sum.elim matrixMatrixDef_114 β) with hm
  have h_step_hyp_60336 : SumStruct134 n (1 : 𝓞 F) := by simpa using (hR (𝓞 F) n).1 1
  have h_step_hyp_23906 : SumStruct134 n (0 : 𝓞 F) := by simpa using (hR (𝓞 F) n).1 0
  have h_step_hyp_27906 : ∀ o, SumStruct134 n (m o) := by
    rintro (_ | i | j)
    · exact h_step_hyp_60336
    · exact h_step_hyp_34200 i
    · exact h_step_hyp_61230 j
  have h_step_hyp_20532 : ∀ o, logHeightFinrankDef_2 (m o) ≤ x := by
    rintro (_ | i | j)
    · exact core_arithmetic_eq_zero_lem_56.trans_le hx0
    · exact log_le_lem_598 (by linarith) (hbf.1 i)
    · refine log_le_lem_598 (by linarith) ((h_step_hyp_57952 j).trans ?_)
      have h_le_hyp_14978 : (k : ℝ) ^ (Nat.clog 2 k + 2) ≤ K :=
        (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast abs_exists_lem_270) _).trans
          (pow_le_pow_right₀ core_arithmetic_eq_lem_3242 (by have := Nat.clog_mono_right 2 abs_exists_lem_270; omega))
      have h1 : (k : ℝ) ^ (Nat.clog 2 k + 2) * (house (Δ : F) * Real.exp l) ≤ K * (H * Real.exp l) :=
        mul_le_mul h_le_hyp_14978 (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
          (mul_nonneg (house_nonneg _) (Real.exp_pos _).le) (by linarith)
      have h2 : 0 ≤ K * (H * Real.exp l) := mul_nonneg (by linarith) (mul_nonneg (by linarith) (Real.exp_pos _).le)
      have h3 : 2 * G = 64 * (K * (H * Real.exp l)) := by rw [hG]; ring
      linarith
  have h_log_le_hyp_144 : Real.log H ≤ (n : ℝ) ^ 3 * (3 * Real.log 2 + 2 * Real.log d + 2 * l) := by
    set B : ℝ := 8 * (d : ℝ) ^ 2 * Real.exp (2 * l) with hB
    have hB1 : 1 ≤ B := by
      have : 1 ≤ (d : ℝ) ^ 2 * Real.exp (2 * l) :=
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ core_arithmetic_eq_lem_3242) (Real.one_le_exp (by linarith))
      linarith
    have h_step_hyp_56482 : house (δ : F) ≤ B := h_le_hyp_12518.trans (by
      have : 0 ≤ (d : ℝ) ^ 2 * Real.exp (2 * l) := by positivity
      linarith)
    have h_step_hyp_16510 : house (Δ : F) ≤ B ^ (n ^ 3) := by
      have hc : ((Δ : 𝓞 F) : F) = (δ : F) ^ (n ^ 3) := by rw [h_step_hyp_61278]; push_cast; rfl
      rw [hc]
      exact (NumberField.house_pow_le _ _).trans (pow_le_pow_left₀ (house_nonneg _) h_step_hyp_56482 _)
    have h_le_hyp_3870 : H ≤ B ^ (n ^ 3) := max_le (one_le_pow₀ hB1) h_step_hyp_16510
    calc Real.log H ≤ Real.log (B ^ (n ^ 3)) := Real.log_le_log (by linarith) h_le_hyp_3870
      _ = (n : ℝ) ^ 3 * (3 * Real.log 2 + 2 * Real.log d + 2 * l) := by
        rw [Real.log_pow, hB, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by norm_num) (by positivity), Real.log_pow, Real.log_exp,
          show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]
        push_cast
        ring
  refine ⟨⟨r, abs_le_lem_928 d hd, Function.extend e m 0, x, ?_, fun I => ?_, ⟨fun I => ?_, ?_⟩, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      exact h_step_hyp_27906 o
    · rw [Function.extend_apply' _ _ _ h]
      exact h_step_hyp_23906
  · by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      exact h_step_hyp_20532 o
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, core_arithmetic_eq_zero_lem_582]
      exact hx0
  · have := matrix_linear_le_lem_2 (d := d) hd hn h_ne_zero_hyp_608 h_le_hyp_1782 h_log_le_hyp_144
    simpa [idealFinrankLogDef_2] using this
  · intro y z hy hyz hxz
    have hpos : 0 ≤ Real.exp (z + finrankLogDef_6 F - x) := (Real.exp_pos _).le
    by_cases hy0 : y = 0
    · subst hy0
      refine ⟨0, by simp, fun _ => rfl, fun I => by simpa using hpos⟩
    obtain ⟨a, ha, h_eq_hyp_310⟩ := finrank_abs_sum_le_lem val_fld_2938 hbf (y : F)
    set rem : 𝓞 F := y - ∑ i, (a i : 𝓞 F) * matrixMatrixDef_114 i with h_step_hyp_7482
    have h_sum_eq_hyp_26 : ((rem : 𝓞 F) : F) = (y : F) - ∑ i, (a i : F) * (matrixMatrixDef_114 i : F) := by
      rw [h_step_hyp_7482]
      push_cast
      rfl
    have h_step_hyp_24200 : SumStruct134 n rem := by
      have hyL : y ∈ submoduleDef_38 hR n := hy
      have hs : ∑ i, (a i : 𝓞 F) * matrixMatrixDef_114 i ∈ submoduleDef_38 hR n :=
        Submodule.sum_mem _ fun i _ => by
          rw [← zsmul_eq_mul]
          exact Submodule.smul_mem _ _ (show matrixMatrixDef_114 i ∈ submoduleDef_38 hR n from h_step_hyp_34200 i)
      exact (submoduleDef_38 hR n).sub_mem hyL hs
    have h_step_hyp_5894 : house ((rem : 𝓞 F) : F) ≤ 2 * d * G := h_sum_eq_hyp_26 ▸ h_eq_hyp_310
    obtain ⟨c', hc', h_norm_hyp_38⟩ := h_step_hyp_61750 rem h_step_hyp_24200
    set cc : Option (Fin d ⊕ Fin k) → ℤ := fun o => o.elim 0 (Sum.elim a c') with hcc
    refine ⟨Function.extend e cc 0, ?_, fun h => absurd h hy0, fun I => ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map,
        Fintype.sum_option, Fintype.sum_sum_type]
      · simp only [e.injective.extend_apply]
        change y = ((0 : ℤ) : 𝓞 F) * 1 + (∑ i, (a i : 𝓞 F) * matrixMatrixDef_114 i + ∑ j, (c' j : 𝓞 F) * β j)
        rw [← hc', h_step_hyp_7482]
        ring
      · intro I _ hI
        have h : ¬∃ o, e o = I := fun ⟨o, ho⟩ => hI (Finset.mem_map.2 ⟨o, Finset.mem_univ _, ho⟩)
        rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Int.cast_zero, zero_mul]
    · by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        rcases o with _ | i | j
        · simpa [hcc] using hpos
        · show |(a i : ℝ)| ≤ Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G))
          exact (ha i).trans (log_exp_le_lem_190 hd val_fld_2938 hxz
            ((finrank_exp_le_lem_14 y).trans (Real.exp_le_exp.2 hyz)))
        · show |(c' j : ℝ)| ≤ Real.exp (z + 100 * (1 + Real.log d) ^ 2 - Real.log (2 * G))
          exact (h_norm_hyp_38 j).trans (log_exp_le_lem_156 hd abs_exists_lem_270 val_fld_2938 hxz (house_nonneg _) h_step_hyp_5894)
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
