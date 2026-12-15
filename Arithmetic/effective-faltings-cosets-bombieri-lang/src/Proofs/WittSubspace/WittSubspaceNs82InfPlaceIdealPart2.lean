import Proofs.WittSubspace.WittSubspaceNs82InfPlaceIdeal

noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.F

section
variable {F : Type} [Field F] [NumberField F]

private lemma inf_place_prop_of_ideal_norm_ideal_lem_2 (x : 𝓞 F) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int]
  simp [Nat.cast_natAbs, Int.cast_abs]

private lemma ideal_norm_ideal_ne_zero_lem_2 (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) : 0 < (Ideal.absNorm I : ℝ) := by
  have : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.pos_of_ne_zero this

private lemma inf_place_finrank_eq_of_prod_lem (s : ℝ) :
    ∏ w : InfinitePlace F, Real.exp s ^ w.mult = Real.exp (finrank ℚ F * s) := by
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]

private lemma inf_place_ideal_norm_exists_of_sum_lem (c : ℝ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * c = finrank ℚ F * c := by
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

private lemma log_exp_mem_of_prime_lem (f : InfinitePlace F → ℝ) (hf : ∀ w, 0 < f w) :
    ∏ w : InfinitePlace F, f w ^ w.mult =
      Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (f w)) := by
  rw [← Real.exp_log (Finset.prod_pos fun w _ => pow_pos (hf w) _),
    Real.log_prod fun w _ => (pow_pos (hf w) _).ne']
  simp_rw [Real.log_pow]

end

theorem witt_subspace_ne_zero_lem_62 : IsWittSubspaceEqPred302 := by
  unfold IsWittSubspaceEqPred302 InfPlaceIdealNormIdealStruct8
  intro h_step_hyp_30342 h_step_hyp_16184 F _ _ a b hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  have hwb : ∀ w : InfinitePlace F, 0 < w (b : F) := fun w => InfinitePlace.pos_iff.2 hbF
  have h_lt_hyp_2154 : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (b : F)) :=
    fun w => lt_of_lt_of_le (hwb w) (le_max_right _ _)
  obtain ⟨I, hI⟩ := (Ideal.dvd_iff_le).2
    (Ideal.span_mono (by simp) : Ideal.span {b} ≤ Ideal.span {a, b})
  have h_step_hyp_9938 : Ideal.span {b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_nonempty_hyp_8 : I ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at hI; exact h_step_hyp_9938 hI
  have h_ideal_ne_zero_hyp : Ideal.span {a, b} ≠ ⊥ := by
    intro h; rw [h, Ideal.bot_mul] at hI; exact h_step_hyp_9938 hI
  have h_integrable_hyp_130 : ∀ y ∈ I, ∃ z : 𝓞 F, z * b = y * a := by
    intro y hy
    have hmem : a * y ∈ Ideal.span {b} := by
      rw [hI]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    exact ⟨z, by rw [hz, mul_comm]⟩
  have h_ideal_norm_ideal_lt_hyp_10 := ideal_norm_ideal_ne_zero_lem_2 _ h_ideal_ne_zero_hyp
  have hnorm : (Ideal.absNorm I : ℝ) * Ideal.absNorm (Ideal.span {a, b}) =
      ∏ w : InfinitePlace F, w (b : F) ^ w.mult := by
    rw [← inf_place_prop_of_ideal_norm_ideal_lem_2, hI, map_mul, Nat.cast_mul, mul_comm]
  have hP := h_step_hyp_16184 F a b hb
  have h_lt_hyp : ∏ w : InfinitePlace F, max (w (a : F)) (w (b : F)) ^ w.mult =
      Real.exp (finrank ℚ F * AbcStatement.ht ((a : F) / b)) * Ideal.absNorm (Ideal.span {a, b}) := by
    rw [log_exp_mem_of_prime_lem _ h_lt_hyp_2154, ← hP, Real.exp_add, Real.exp_log h_ideal_norm_ideal_lt_hyp_10]
  set t : InfinitePlace F → ℝ := fun w =>
    w (b : F) * Real.exp (AbcStatement.ht ((a : F) / b)) / max (w (a : F)) (w (b : F)) with ht
  have h_lt_hyp_462 : ∀ w, 0 < t w := fun w => div_pos (mul_pos (hwb w) (Real.exp_pos _)) (h_lt_hyp_2154 w)
  have mvpoly_poly_tot_deg_le_lem_206 : (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult := by
    apply le_of_eq
    simp only [ht, div_pow, mul_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    rw [inf_place_finrank_eq_of_prod_lem, h_lt_hyp, ← hnorm]
    have := (Real.exp_pos (finrank ℚ F * AbcStatement.ht ((a : F) / b))).ne'
    field_simp
  obtain ⟨μ, h_step_hyp_37714, hμ0, h_step_hyp_60608⟩ := h_step_hyp_30342 F I h_nonempty_hyp_8 t h_lt_hyp_462 mvpoly_poly_tot_deg_le_lem_206
  obtain ⟨a₁, ha₁⟩ := h_integrable_hyp_130 μ h_step_hyp_37714
  have h_ne_zero_hyp_366 : (μ : F) ≠ 0 := by exact_mod_cast hμ0
  have h_step_hyp_26414 : ∀ w : InfinitePlace F, 0 < w (μ : F) := fun w => InfinitePlace.pos_iff.2 h_ne_zero_hyp_366
  have h_step_hyp_14294 : ∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (μ : F))) ≤
      AbcStatement.ht ((a : F) / b) + discrLogAbsDef_6 F := by
    intro w
    have hmul : w (a₁ : F) * w (b : F) = w (μ : F) * w (a : F) := by
      have := congrArg (fun x : 𝓞 F => w (x : F)) ha₁
      simpa using this
    have h_step_hyp_54292 : max (w (a₁ : F)) (w (μ : F)) * w (b : F) =
        w (μ : F) * max (w (a : F)) (w (b : F)) := by
      rw [max_mul_of_nonneg _ _ (hwb w).le, mul_max_of_nonneg _ _ (h_step_hyp_26414 w).le, hmul]
    have key : max (w (a₁ : F)) (w (μ : F)) * w (b : F) ≤
        Real.exp (AbcStatement.ht ((a : F) / b) + discrLogAbsDef_6 F) * w (b : F) := by
      rw [h_step_hyp_54292]
      calc w (μ : F) * max (w (a : F)) (w (b : F))
          ≤ Real.exp (discrLogAbsDef_6 F) * t w * max (w (a : F)) (w (b : F)) :=
            mul_le_mul_of_nonneg_right (h_step_hyp_60608 w) (h_lt_hyp_2154 w).le
        _ = Real.exp (AbcStatement.ht ((a : F) / b) + discrLogAbsDef_6 F) * w (b : F) := by
            have := (h_lt_hyp_2154 w).ne'
            simp only [ht, Real.exp_add]
            field_simp
    have hle := le_of_mul_le_mul_right key (hwb w)
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le (h_step_hyp_26414 w) (le_max_right _ _))]
    exact hle
  refine ⟨a₁, μ, hμ0, ha₁, h_step_hyp_14294, ?_⟩
  have hq : (a₁ : F) / μ = (a : F) / b := by
    rw [div_eq_div_iff h_ne_zero_hyp_366 hbF]
    have : (a₁ : F) * b = μ * a := by exact_mod_cast ha₁
    rw [this, mul_comm]
  have hP2 := h_step_hyp_16184 F a₁ μ hμ0
  rw [hq] at hP2
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a₁ : F)) (w (μ : F))) ≤
      finrank ℚ F * (AbcStatement.ht ((a : F) / b) + discrLogAbsDef_6 F) := by
    rw [← inf_place_ideal_norm_exists_of_sum_lem]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h_step_hyp_14294 w) (Nat.cast_nonneg _)
  linarith

end Arithmetic2.WittSubspaceNs82
