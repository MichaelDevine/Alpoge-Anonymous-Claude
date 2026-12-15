import Proofs.WittSubspace.FLogNorm

noncomputable section
namespace Arithmetic2.F
open NumberField Module Arithmetic2.WittSubspaceNs70

section
variable {F : Type} [Field F] [NumberField F]

lemma discr_abs_le_lem_16 : 0 ≤ discrLogAbsDef_6 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold discrLogAbsDef_6
  linarith

lemma witt_subspace_le_of_inf_place_exp_lem_2 (x : 𝓞 F) (s : ℝ) (hs : 0 ≤ s)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp s) : logHeightFinrankDef_2 x ≤ s := by
  have h1 : house (x : F) ≤ Real.exp s := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos s).le).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (x : F)) φ = φ (x : F) := by simp
    rw [e1]
    have h2 := h (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at h2
  unfold logHeightFinrankDef_2
  rw [Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hs) h1

lemma ideal_norm_ideal_log_le_lem_4 (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    0 ≤ Real.log (Ideal.absNorm I : ℝ) := by
  apply Real.log_nonneg
  have : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this

end

theorem finrank_lt_lem_18 : IsWittSubspaceEqPred838 := by
  unfold IsWittSubspaceEqPred838 InfPlaceIdealNormIdealStruct4
  intro h_step_hyp_30342 h_step_hyp_16372 h_step_hyp_10860 F _ _ X B hB hX
  have h_lt_hyp_842 : (0 : ℝ) < (finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  have h_mem_hyp_4368 : (finrank ℚ F : ℝ) ≠ 0 := h_lt_hyp_842.ne'
  obtain ⟨a', c', h_step_hyp_58960, log_height_le_lem_26⟩ := IsFractionRing.div_surjective (A := 𝓞 F) X
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero h_step_hyp_58960
  have h_step_hyp_42360 : (a' : F) / (c' : F) = X := log_height_le_lem_26
  have h_ne_zero_hyp_82 : (c' : F) ≠ 0 := by exact_mod_cast hc0
  have h_step_hyp_5936 : (a' : F) = X * c' := by rw [← h_step_hyp_42360]; field_simp
  have hle : Ideal.span {c'} ≤ Ideal.span {a', c'} := Ideal.span_mono (by simp)
  obtain ⟨J, matrix_eq_zero_lem_168⟩ := (Ideal.dvd_iff_le).2 hle
  have h_ideal_hyp_86 : Ideal.span {c'} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_ideal_ne_zero_hyp : J ≠ ⊥ := by
    rintro rfl; rw [Ideal.mul_bot] at matrix_eq_zero_lem_168; exact h_ideal_hyp_86 matrix_eq_zero_lem_168
  have h_finrank_ne_zero_hyp_2 : Ideal.span {a', c'} ≠ ⊥ := by
    intro h; rw [h, Ideal.bot_mul] at matrix_eq_zero_lem_168; exact h_ideal_hyp_86 matrix_eq_zero_lem_168
  have h_exists_hyp_230 : ∀ y ∈ J, ∃ z : 𝓞 F, (z : F) = X * y := by
    intro y hy
    have hmem : a' * y ∈ Ideal.span {c'} := by
      rw [matrix_eq_zero_lem_168]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨z, ?_⟩
    have hz' : (z : F) * c' = a' * y := by exact_mod_cast hz
    apply mul_right_cancel₀ h_ne_zero_hyp_82
    rw [hz', h_step_hyp_5936]; ring
  have h_ideal_norm_ideal_lt_hyp_10 : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => h_ideal_ne_zero_hyp (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have h_ideal_norm_ideal_lt_hyp_18 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {a', c'}) ≠ 0 := fun h => h_finrank_ne_zero_hyp_2 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Real.log (Ideal.absNorm J : ℝ) = L := ⟨_, rfl⟩
  have h_le_hyp_4022 : 0 ≤ L := hL ▸ ideal_norm_ideal_log_le_lem_4 J h_ideal_ne_zero_hyp
  have h_exp_hyp_44 : Real.exp L = (Ideal.absNorm J : ℝ) := by rw [← hL, Real.exp_log h_ideal_norm_ideal_lt_hyp_10]
  have hnorm : logNorm c' = Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + L := by
    have h1 : (Ideal.absNorm (Ideal.span {c'}) : ℝ) =
        (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) * (Ideal.absNorm J : ℝ) := by
      rw [matrix_eq_zero_lem_168, map_mul, Nat.cast_mul]
    rw [Ideal.absNorm_span_singleton] at h1
    unfold logNorm
    rw [← hL, ← Real.log_mul h_ideal_norm_ideal_lt_hyp_18.ne' h_ideal_norm_ideal_lt_hyp_10.ne', ← h1]
    simp [Nat.cast_natAbs, Int.cast_abs]
  obtain ⟨S, hS⟩ : ∃ S : ℝ,
      ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X)) = S := ⟨_, rfl⟩
  have hS0 : 0 ≤ S := hS ▸ Finset.sum_nonneg fun w _ =>
    mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg (le_max_left _ _))
  have hSB : S ≤ (finrank ℚ F : ℝ) * B := by
    rw [← hS]
    calc ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w X))
        ≤ ∑ w : InfinitePlace F, (w.mult : ℝ) * B := by
          refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          rw [Real.log_le_iff_le_exp (lt_of_lt_of_le one_pos (le_max_left _ _))]
          exact max_le (Real.one_le_exp hB) (hX w)
      _ = (finrank ℚ F : ℝ) * B := by
          rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
  have val_fld_1424 := h_step_hyp_16372 F a' c' hc0
  rw [h_step_hyp_42360, hS, hnorm] at val_fld_1424
  have h_eq_hyp_7622 : (finrank ℚ F : ℝ) * AbcStatement.ht X = L + S := by linarith
  have h_eq_hyp_5348 : L / (finrank ℚ F : ℝ) ≤ AbcStatement.ht X := by
    rw [div_le_iff₀ h_lt_hyp_842, mul_comm]; linarith
  have h_mem_hyp_3708 : (finrank ℚ F : ℝ) * (L / (finrank ℚ F : ℝ)) = L := by field_simp
  obtain ⟨c, h_step_hyp_17692, h_step_hyp_30640, h_step_hyp_22396⟩ := h_step_hyp_30342 F J h_ideal_ne_zero_hyp (fun _ => Real.exp (L / (finrank ℚ F : ℝ)))
    (fun _ => Real.exp_pos _) (by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, h_mem_hyp_3708, h_exp_hyp_44])
  obtain ⟨a, ha⟩ := h_exists_hyp_230 c h_step_hyp_17692
  have hcF : (c : F) ≠ 0 := by exact_mod_cast h_step_hyp_30640
  have mvpoly_poly_supp_mem_lem_114 : 0 ≤ discrLogAbsDef_6 F + L / (finrank ℚ F : ℝ) := by
    have := discr_abs_le_lem_16 (F := F); have := div_nonneg h_le_hyp_4022 h_lt_hyp_842.le; linarith
  have h_step_hyp_4094 : logHeightFinrankDef_2 c ≤ discrLogAbsDef_6 F + L / (finrank ℚ F : ℝ) := by
    refine witt_subspace_le_of_inf_place_exp_lem_2 c _ mvpoly_poly_supp_mem_lem_114 fun w => ?_
    rw [Real.exp_add]; exact h_step_hyp_22396 w
  have h_le_hyp_1254 : logHeightFinrankDef_2 a ≤ B + (discrLogAbsDef_6 F + L / (finrank ℚ F : ℝ)) := by
    refine witt_subspace_le_of_inf_place_exp_lem_2 a _ (by linarith) fun w => ?_
    rw [ha, map_mul, Real.exp_add, Real.exp_add]
    exact mul_le_mul (hX w) (h_step_hyp_22396 w) (w.1.nonneg _) (Real.exp_pos _).le
  have hac : (a : F) / c = X := by rw [ha, mul_div_assoc, div_self hcF, mul_one]
  have val_fld_2760 := h_step_hyp_16372 F a c h_step_hyp_30640
  rw [hac, hS] at val_fld_2760
  have h_ideal_eq_hyp_54 := ideal_norm_ideal_log_le_lem_4 (Ideal.span {a, c}) (by
    intro h; rw [Ideal.span_eq_bot] at h; exact h_step_hyp_30640 (h c (by simp)))
  have hneg : logHeightFinrankDef_2 (-a) = logHeightFinrankDef_2 a := (h_step_hyp_10860 F a a).2.2.1
  have hsub : logHeightFinrankDef_2 (c + -a) ≤ max (logHeightFinrankDef_2 c) (logHeightFinrankDef_2 (-a)) + 1 := (h_step_hyp_10860 F c (-a)).2.1
  have h_le_hyp_4490 : logNorm c ≤ (finrank ℚ F : ℝ) * logHeightFinrankDef_2 c := ((h_step_hyp_10860 F c c).2.2.2.2.2.1 h_step_hyp_30640).2
  have h_eq_hyp_8648 := mul_le_mul_of_nonneg_left h_step_hyp_4094 h_lt_hyp_842.le
  rw [mul_add, h_mem_hyp_3708] at h_eq_hyp_8648
  refine ⟨a, c, h_step_hyp_30640, ha, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg]
    rw [hneg] at hsub
    have : max (logHeightFinrankDef_2 c) (logHeightFinrankDef_2 a) ≤ AbcStatement.ht X + discrLogAbsDef_6 F + B := max_le (by linarith) (by linarith)
    linarith
  · rw [mul_sub]; linarith
  · linarith
