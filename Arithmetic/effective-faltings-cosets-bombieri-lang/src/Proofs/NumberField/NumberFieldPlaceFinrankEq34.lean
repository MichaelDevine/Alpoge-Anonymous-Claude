import Proofs.NumberField.NumberFieldPlaceMvpoly54

noncomputable section
namespace aux_sym_5167.AuxNs477
open NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.F

section
variable {F : Type} [Field F] [NumberField F]

private lemma place_ideal_eq_lem_2 (x : 𝓞 F) :
    (Ideal.absNorm (Ideal.span {x}) : ℝ) = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, Ideal.absNorm_span_singleton, ← Algebra.coe_norm_int]
  simp [Nat.cast_natAbs, Int.cast_abs]

private lemma ideal_lt_lem_3 (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) : 0 < (Ideal.absNorm I : ℝ) := by
  have : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.pos_of_ne_zero this

private lemma place_finrank_eq_lem_8 (s : ℝ) :
    ∏ w : InfinitePlace F, Real.exp s ^ w.mult = Real.exp (finrank ℚ F * s) := by
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul]

private lemma place_sum_lem_2 (c : ℝ) :
    ∑ w : InfinitePlace F, (w.mult : ℝ) * c = finrank ℚ F * c := by
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]

private lemma exp_log_lem_4 (f : InfinitePlace F → ℝ) (hf : ∀ w, 0 < f w) :
    ∏ w : InfinitePlace F, f w ^ w.mult =
      Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (f w)) := by
  rw [← Real.exp_log (Finset.prod_pos fun w _ => pow_pos (hf w) _),
    Real.log_prod fun w _ => (pow_pos (hf w) _).ne']
  simp_rw [Real.log_pow]

end

theorem aux_lem_6374 : auxDef_2650 := by
  unfold auxDef_2650 numberFieldPlaceFinrankDef_33
  intro h_step_26780 h_step_14264 F _ _ a b hb
  have hbF : (b : F) ≠ 0 := by exact_mod_cast hb
  have hwb : ∀ w : InfinitePlace F, 0 < w (b : F) := fun w => InfinitePlace.pos_iff.2 hbF
  have h_step_52482 : ∀ w : InfinitePlace F, 0 < max (w (a : F)) (w (b : F)) :=
    fun w => lt_of_lt_of_le (hwb w) (le_max_right _ _)
  obtain ⟨I, hI⟩ := (Ideal.dvd_iff_le).2
    (Ideal.span_mono (by simp) : Ideal.span {b} ≤ Ideal.span {a, b})
  have h_step_8747 : Ideal.span {b} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_step_11975 : I ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at hI; exact h_step_8747 hI
  have h_step_9750 : Ideal.span {a, b} ≠ ⊥ := by
    intro h; rw [h, Ideal.bot_mul] at hI; exact h_step_8747 hI
  have h_step_42568 : ∀ y ∈ I, ∃ z : 𝓞 F, z * b = y * a := by
    intro y hy
    have hmem : a * y ∈ Ideal.span {b} := by
      rw [hI]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    exact ⟨z, by rw [hz, mul_comm]⟩
  have h_step_30056 := ideal_lt_lem_3 _ h_step_9750
  have hnorm : (Ideal.absNorm I : ℝ) * Ideal.absNorm (Ideal.span {a, b}) =
      ∏ w : InfinitePlace F, w (b : F) ^ w.mult := by
    rw [← place_ideal_eq_lem_2, hI, map_mul, Nat.cast_mul, mul_comm]
  have hP := h_step_14264 F a b hb
  have h_step_39 : ∏ w : InfinitePlace F, max (w (a : F)) (w (b : F)) ^ w.mult =
      Real.exp (finrank ℚ F * aux_sym_4157.ht ((a : F) / b)) * Ideal.absNorm (Ideal.span {a, b}) := by
    rw [exp_log_lem_4 _ h_step_52482, ← hP, Real.exp_add, Real.exp_log h_step_30056]
  set t : InfinitePlace F → ℝ := fun w =>
    w (b : F) * Real.exp (aux_sym_4157.ht ((a : F) / b)) / max (w (a : F)) (w (b : F)) with ht
  have h_step_12154 : ∀ w, 0 < t w := fun w => div_pos (mul_pos (hwb w) (Real.exp_pos _)) (h_step_52482 w)
  have aux_sym_8200 : (Ideal.absNorm I : ℝ) ≤ ∏ w, t w ^ w.mult := by
    apply le_of_eq
    simp only [ht, div_pow, mul_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib]
    rw [place_finrank_eq_lem_8, h_step_39, ← hnorm]
    have := (Real.exp_pos (finrank ℚ F * aux_sym_4157.ht ((a : F) / b))).ne'
    field_simp
  obtain ⟨μ, h_step_33305, hμ0, h_step_53648⟩ := h_step_26780 F I h_step_11975 t h_step_12154 aux_sym_8200
  obtain ⟨a₁, ha₁⟩ := h_step_42568 μ h_step_33305
  have h_step_10784 : (μ : F) ≠ 0 := by exact_mod_cast hμ0
  have h_step_23360 : ∀ w : InfinitePlace F, 0 < w (μ : F) := fun w => InfinitePlace.pos_iff.2 h_step_10784
  have h_step_12597 : ∀ w : InfinitePlace F, Real.log (max (w (a₁ : F)) (w (μ : F))) ≤
      aux_sym_4157.ht ((a : F) / b) + aux_sym_7133 F := by
    intro w
    have hmul : w (a₁ : F) * w (b : F) = w (μ : F) * w (a : F) := by
      have := congrArg (fun x : 𝓞 F => w (x : F)) ha₁
      simpa using this
    have h_step_48077 : max (w (a₁ : F)) (w (μ : F)) * w (b : F) =
        w (μ : F) * max (w (a : F)) (w (b : F)) := by
      rw [max_mul_of_nonneg _ _ (hwb w).le, mul_max_of_nonneg _ _ (h_step_23360 w).le, hmul]
    have key : max (w (a₁ : F)) (w (μ : F)) * w (b : F) ≤
        Real.exp (aux_sym_4157.ht ((a : F) / b) + aux_sym_7133 F) * w (b : F) := by
      rw [h_step_48077]
      calc w (μ : F) * max (w (a : F)) (w (b : F))
          ≤ Real.exp (aux_sym_7133 F) * t w * max (w (a : F)) (w (b : F)) :=
            mul_le_mul_of_nonneg_right (h_step_53648 w) (h_step_52482 w).le
        _ = Real.exp (aux_sym_4157.ht ((a : F) / b) + aux_sym_7133 F) * w (b : F) := by
            have := (h_step_52482 w).ne'
            simp only [ht, Real.exp_add]
            field_simp
    have hle := le_of_mul_le_mul_right key (hwb w)
    rw [Real.log_le_iff_le_exp (lt_of_lt_of_le (h_step_23360 w) (le_max_right _ _))]
    exact hle
  refine ⟨a₁, μ, hμ0, ha₁, h_step_12597, ?_⟩
  have hq : (a₁ : F) / μ = (a : F) / b := by
    rw [div_eq_div_iff h_step_10784 hbF]
    have : (a₁ : F) * b = μ * a := by exact_mod_cast ha₁
    rw [this, mul_comm]
  have hP2 := h_step_14264 F a₁ μ hμ0
  rw [hq] at hP2
  have hsum : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max (w (a₁ : F)) (w (μ : F))) ≤
      finrank ℚ F * (aux_sym_4157.ht ((a : F) / b) + aux_sym_7133 F) := by
    rw [← place_sum_lem_2]
    exact Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h_step_12597 w) (Nat.cast_nonneg _)
  linarith

end aux_sym_5167.AuxNs477
