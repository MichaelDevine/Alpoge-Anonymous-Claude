import Proofs.CoreArithmetic.Bounded2CoreArithmeticEqPart22

noncomputable section
namespace Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
open NumberField Module Arithmetic2.WittSubspaceNs70

variable {F : Type} [Field F] [NumberField F]

private theorem discr_abs_le_lem_26 : 0 ≤ discrFinrankLogDef_4 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem finrank_log_le_lem_46 : 4 * (1 + Real.log (finrank ℚ F)) ^ 2 ≤ finrankLogDef_16 F := by
  have := discr_abs_le_lem_26 (F := F)
  unfold finrankLogDef_16
  nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

private theorem core_arithmetic_le_lem_1668 : 0 ≤ finrankLogDef_16 F :=
  le_trans (by positivity) (finrank_log_le_lem_46 (F := F))

private theorem abs_le_lem_928 (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (d + 1) ≤ 4 * d := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < d + 1 at h
  omega

private theorem core_arithmetic_eq_lem_21908 {d r : ℕ} (h : d + 1 ≤ 2 ^ r) :
    ∃ e : Option (Fin d) ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option (Fin d) ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩

private theorem core_arithmetic_eq_zero_lem_56 : logHeightFinrankDef_2 (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [logHeightFinrankDef_2, h]

private theorem core_arithmetic_eq_zero_lem_582 : logHeightFinrankDef_2 (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [logHeightFinrankDef_2, h]

private theorem finrank_exp_le_lem_14 (x : 𝓞 F) : house (x : F) ≤ Real.exp (logHeightFinrankDef_2 x) := by
  rw [logHeightFinrankDef_2, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem core_arithmetic_le_of_finrank_lem {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (hω : FinrankExpStruct2 F ω)
    (j : Fin (finrank ℚ F)) : logHeightFinrankDef_2 (ω j) ≤ finrankLogDef_16 F := by
  have hS : 1 ≤ finrankLogExpDef F := Real.one_le_exp (by positivity)
  have hD : 1 ≤ Real.exp (discrFinrankLogDef_4 F) := Real.one_le_exp discr_abs_le_lem_26
  calc logHeightFinrankDef_2 (ω j) ≤ Real.log (finrankLogExpDef F * Real.exp (discrFinrankLogDef_4 F)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (one_le_mul_of_one_le_of_one_le hS hD) (hω.inf_place_exp_le_lem_6 j))
    _ = 4 * (1 + Real.log (finrank ℚ F)) ^ 2 + discrFinrankLogDef_4 F := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, finrankLogExpDef, Real.log_exp]
    _ ≤ finrankLogDef_16 F := by
        unfold finrankLogDef_16
        nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

theorem core_arithmetic_eq_lem_10134 : IsCoreArithmeticEqPred2740 := by
  intro basis F _ _
  classical
  obtain ⟨ω, hω⟩ := basis F
  have core_arithmetic_exists_lem_828 : 0 < finrank ℚ F := finrank_pos
  obtain ⟨e, he⟩ := core_arithmetic_eq_lem_21908 (d := finrank ℚ F) (r := Nat.clog 2 (finrank ℚ F + 1))
    (Nat.le_pow_clog (by norm_num) _)
  let m : Option (Fin (finrank ℚ F)) → 𝓞 F := fun o => o.elim 1 fun j => ω j
  refine ⟨⟨Nat.clog 2 (finrank ℚ F + 1), abs_le_lem_928 _ core_arithmetic_exists_lem_828, Function.extend e m 0, ?_, ?_, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · intro I
    by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      cases o with
      | none => exact core_arithmetic_eq_zero_lem_56.trans_le core_arithmetic_le_lem_1668
      | some j => exact core_arithmetic_le_of_finrank_lem hω j
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, core_arithmetic_eq_zero_lem_582]
      exact core_arithmetic_le_lem_1668
  · intro x
    let c : Option (Fin (finrank ℚ F)) → ℤ := fun o => o.elim 0 fun j => ω.repr x j
    refine ⟨Function.extend e c 0, ?_, ?_, ?_⟩
    · rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)), Finset.sum_map,
        Fintype.sum_option]
      · simp only [e.injective.extend_apply, c, m, Option.elim, Int.cast_zero, zero_mul, zero_add]
        conv_lhs => rw [← ω.sum_repr x]
        simp [zsmul_eq_mul]
      · intro I _ hI
        have h : ¬∃ o, e o = I := fun ⟨o, ho⟩ => hI (Finset.mem_map.2 ⟨o, Finset.mem_univ _, ho⟩)
        rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, Int.cast_zero, zero_mul]
    · rintro rfl
      funext I
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o <;> simp [c]
      · rw [Function.extend_apply' _ _ _ h]
    · intro I
      have hpos : 0 ≤ Real.exp (finrankLogDef_16 F + logHeightFinrankDef_2 x) := (Real.exp_pos _).le
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o with
        | none => simpa [c] using hpos
        | some j =>
          have hS : finrankLogExpDef F ≤ Real.exp (finrankLogDef_16 F) :=
            Real.exp_le_exp.2 finrank_log_le_lem_46
          calc |((ω.repr x j : ℤ) : ℝ)| ≤ finrankLogExpDef F * house (x : F) := hω.abs_le_fld_16 x j
            _ ≤ Real.exp (finrankLogDef_16 F) * Real.exp (logHeightFinrankDef_2 x) :=
              mul_le_mul hS (finrank_exp_le_lem_14 x) (house_nonneg _) (Real.exp_pos _).le
            _ = Real.exp (finrankLogDef_16 F + logHeightFinrankDef_2 x) := (Real.exp_add _ _).symm
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos

end Arithmetic2.AllDegreesForm.CoreArithmeticNs2854.Bounded2
