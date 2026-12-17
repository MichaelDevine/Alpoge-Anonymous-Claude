import Proofs.General.AuxLemmas597

noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
open NumberField Module aux_sym_5167.aux_sym_349

variable {F : Type} [Field F] [NumberField F]

private theorem aux_le_lem_5758 : 0 ≤ numberFieldFinrankLogDef_102 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  exact div_nonneg (Real.log_nonneg h) (Nat.cast_nonneg _)

private theorem finrank_log_le_lem_23 : 4 * (1 + Real.log (finrank ℚ F)) ^ 2 ≤ aux_sym_9469 F := by
  have := aux_le_lem_5758 (F := F)
  unfold aux_sym_9469
  nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

private theorem aux_le_lem_2429 : 0 ≤ aux_sym_9469 F :=
  le_trans (by positivity) (finrank_log_le_lem_23 (F := F))

private theorem log_le_lem_329 (d : ℕ) (hd : 0 < d) : 2 ^ Nat.clog 2 (d + 1) ≤ 4 * d := by
  have h := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := d + 1) (by omega)
  have hr : 0 < Nat.clog 2 (d + 1) := Nat.clog_pos (by norm_num) (by omega)
  obtain ⟨t, ht⟩ : ∃ t, Nat.clog 2 (d + 1) = t + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hr).symm⟩
  rw [ht, pow_succ]
  rw [ht] at h
  change 2 ^ t < d + 1 at h
  omega

private theorem finset_option_eq_lem_2 {d r : ℕ} (h : d + 1 ≤ 2 ^ r) :
    ∃ e : Option (Fin d) ↪ Finset (Fin r), e none = ∅ := by
  classical
  obtain ⟨e₀⟩ : Nonempty (Option (Fin d) ↪ Finset (Fin r)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  exact ⟨e₀.trans (Equiv.swap (e₀ none) ∅).toEmbedding, by simp⟩

private theorem aux_eq_zero_lem_103 : aux_sym_2211 (1 : 𝓞 F) = 0 := by
  have h : house (1 : F) = 1 := by simpa using house_intCast (K := F) 1
  simp [aux_sym_2211, h]

private theorem aux_eq_zero_lem_1206 : aux_sym_2211 (0 : 𝓞 F) = 0 := by
  have h : house (0 : F) = 0 := by simpa using house_intCast (K := F) 0
  simp [aux_sym_2211, h]

private theorem exp_le_lem_274 (x : 𝓞 F) : house (x : F) ≤ Real.exp (aux_sym_2211 x) := by
  rw [aux_sym_2211, Real.exp_log (lt_of_lt_of_le one_pos (le_max_left _ _))]
  exact le_max_right _ _

private theorem le_of_finrank_lem_2 {ω : Basis (Fin (finrank ℚ F)) ℤ (𝓞 F)} (hω : FinrankExpStruct F ω)
    (j : Fin (finrank ℚ F)) : aux_sym_2211 (ω j) ≤ aux_sym_9469 F := by
  have hS : 1 ≤ finrankExpLogDef F := Real.one_le_exp (by positivity)
  have hD : 1 ≤ Real.exp (numberFieldFinrankLogDef_102 F) := Real.one_le_exp aux_le_lem_5758
  calc aux_sym_2211 (ω j) ≤ Real.log (finrankExpLogDef F * Real.exp (numberFieldFinrankLogDef_102 F)) :=
        Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _))
          (max_le (one_le_mul_of_one_le_of_one_le hS hD) (hω.aux_sym_7599 j))
    _ = 4 * (1 + Real.log (finrank ℚ F)) ^ 2 + numberFieldFinrankLogDef_102 F := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_exp, finrankExpLogDef, Real.log_exp]
    _ ≤ aux_sym_9469 F := by
        unfold aux_sym_9469
        nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]

theorem aux_lem_13107 : auxDef_12688 := by
  intro basis F _ _
  classical
  obtain ⟨ω, hω⟩ := basis F
  have aux_sym_6653 : 0 < finrank ℚ F := finrank_pos
  obtain ⟨e, he⟩ := finset_option_eq_lem_2 (d := finrank ℚ F) (r := Nat.clog 2 (finrank ℚ F + 1))
    (Nat.le_pow_clog (by norm_num) _)
  let m : Option (Fin (finrank ℚ F)) → 𝓞 F := fun o => o.elim 1 fun j => ω j
  refine ⟨⟨Nat.clog 2 (finrank ℚ F + 1), log_le_lem_329 _ aux_sym_6653, Function.extend e m 0, ?_, ?_, ?_⟩⟩
  · rw [← he, e.injective.extend_apply]
    rfl
  · intro I
    by_cases h : ∃ o, e o = I
    · obtain ⟨o, rfl⟩ := h
      rw [e.injective.extend_apply]
      cases o with
      | none => exact aux_eq_zero_lem_103.trans_le aux_le_lem_2429
      | some j => exact le_of_finrank_lem_2 hω j
    · rw [Function.extend_apply' _ _ _ h, Pi.zero_apply, aux_eq_zero_lem_1206]
      exact aux_le_lem_2429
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
      have hpos : 0 ≤ Real.exp (aux_sym_9469 F + aux_sym_2211 x) := (Real.exp_pos _).le
      by_cases h : ∃ o, e o = I
      · obtain ⟨o, rfl⟩ := h
        rw [e.injective.extend_apply]
        cases o with
        | none => simpa [c] using hpos
        | some j =>
          have hS : finrankExpLogDef F ≤ Real.exp (aux_sym_9469 F) :=
            Real.exp_le_exp.2 finrank_log_le_lem_23
          calc |((ω.repr x j : ℤ) : ℝ)| ≤ finrankExpLogDef F * house (x : F) := hω.fld_2188 x j
            _ ≤ Real.exp (aux_sym_9469 F) * Real.exp (aux_sym_2211 x) :=
              mul_le_mul hS (exp_le_lem_274 x) (house_nonneg _) (Real.exp_pos _).le
            _ = Real.exp (aux_sym_9469 F + aux_sym_2211 x) := (Real.exp_add _ _).symm
      · rw [Function.extend_apply' _ _ _ h]
        simpa using hpos

end aux_sym_5167.aux_sym_10058.AuxNs4887.aux_sym_388
