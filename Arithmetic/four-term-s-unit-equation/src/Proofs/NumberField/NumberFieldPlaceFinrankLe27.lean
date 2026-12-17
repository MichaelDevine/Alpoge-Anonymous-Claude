import Proofs.NumberField.NumberFieldPlaceFinrank22

noncomputable section
namespace aux_sym_5167.F
open NumberField Module aux_sym_5167.aux_sym_349

section
variable {F : Type} [Field F] [NumberField F]

lemma aux_le_lem_4227 : 0 ≤ aux_sym_7133 F := by
  have h : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have := Real.log_nonneg h
  unfold aux_sym_7133
  linarith

lemma le_of_place_exp_lem_2 (x : 𝓞 F) (s : ℝ) (hs : 0 ≤ s)
    (h : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp s) : aux_sym_2211 x ≤ s := by
  have h1 : house (x : F) ≤ Real.exp s := by
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos s).le).2 fun φ => ?_
    have e1 : (canonicalEmbedding F (x : F)) φ = φ (x : F) := by simp
    rw [e1]
    have h2 := h (InfinitePlace.mk φ)
    rwa [InfinitePlace.apply] at h2
  unfold aux_sym_2211
  rw [Real.log_le_iff_le_exp (by positivity)]
  exact max_le (Real.one_le_exp hs) h1

lemma ideal_log_le_lem_7 (I : Ideal (𝓞 F)) (hI : I ≠ ⊥) :
    0 ≤ Real.log (Ideal.absNorm I : ℝ) := by
  apply Real.log_nonneg
  have : Ideal.absNorm I ≠ 0 := fun h => hI (Ideal.absNorm_eq_zero_iff.1 h)
  exact_mod_cast Nat.one_le_iff_ne_zero.2 this

end

theorem aux_lem_4970 : auxDef_7303 := by
  unfold auxDef_7303 numberFieldPlaceFinrankDef_24
  intro h_step_26780 h_step_14418 h_step_9538 F _ _ X B hB hX
  have h_step_21006 : (0 : ℝ) < (finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
  have h_step_55943 : (finrank ℚ F : ℝ) ≠ 0 := h_step_21006.ne'
  obtain ⟨a', c', h_step_52186, aux_sym_2075⟩ := IsFractionRing.div_surjective (A := 𝓞 F) X
  have hc0 : c' ≠ 0 := nonZeroDivisors.ne_zero h_step_52186
  have h_step_37375 : (a' : F) / (c' : F) = X := aux_sym_2075
  have h_step_2319 : (c' : F) ≠ 0 := by exact_mod_cast hc0
  have h_step_5195 : (a' : F) = X * c' := by rw [← h_step_37375]; field_simp
  have hle : Ideal.span {c'} ≤ Ideal.span {a', c'} := Ideal.span_mono (by simp)
  obtain ⟨J, aux_sym_5952⟩ := (Ideal.dvd_iff_le).2 hle
  have h_step_34026 : Ideal.span {c'} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have h_step_9750 : J ≠ ⊥ := by
    rintro rfl; rw [Ideal.mul_bot] at aux_sym_5952; exact h_step_34026 aux_sym_5952
  have h_step_31870 : Ideal.span {a', c'} ≠ ⊥ := by
    intro h; rw [h, Ideal.bot_mul] at aux_sym_5952; exact h_step_34026 aux_sym_5952
  have h_step_25539 : ∀ y ∈ J, ∃ z : 𝓞 F, (z : F) = X * y := by
    intro y hy
    have hmem : a' * y ∈ Ideal.span {c'} := by
      rw [aux_sym_5952]; exact Ideal.mul_mem_mul (Ideal.subset_span (by simp)) hy
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.1 hmem
    refine ⟨z, ?_⟩
    have hz' : (z : F) * c' = a' * y := by exact_mod_cast hz
    apply mul_right_cancel₀ h_step_2319
    rw [hz', h_step_5195]; ring
  have h_step_30056 : (0 : ℝ) < (Ideal.absNorm J : ℝ) := by
    have : Ideal.absNorm J ≠ 0 := fun h => h_step_9750 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  have h_step_42000 : (0 : ℝ) < (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) := by
    have : Ideal.absNorm (Ideal.span {a', c'}) ≠ 0 := fun h => h_step_31870 (Ideal.absNorm_eq_zero_iff.1 h)
    exact_mod_cast Nat.pos_of_ne_zero this
  obtain ⟨L, hL⟩ : ∃ L : ℝ, Real.log (Ideal.absNorm J : ℝ) = L := ⟨_, rfl⟩
  have h_step_14704 : 0 ≤ L := hL ▸ ideal_log_le_lem_7 J h_step_9750
  have h_step_13604 : Real.exp L = (Ideal.absNorm J : ℝ) := by rw [← hL, Real.exp_log h_step_30056]
  have hnorm : aux_sym_4393 c' = Real.log (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) + L := by
    have h1 : (Ideal.absNorm (Ideal.span {c'}) : ℝ) =
        (Ideal.absNorm (Ideal.span {a', c'}) : ℝ) * (Ideal.absNorm J : ℝ) := by
      rw [aux_sym_5952, map_mul, Nat.cast_mul]
    rw [Ideal.absNorm_span_singleton] at h1
    unfold aux_sym_4393
    rw [← hL, ← Real.log_mul h_step_42000.ne' h_step_30056.ne', ← h1]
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
  have aux_sym_2568 := h_step_14418 F a' c' hc0
  rw [h_step_37375, hS, hnorm] at aux_sym_2568
  have h_step_43670 : (finrank ℚ F : ℝ) * aux_sym_4157.ht X = L + S := by linarith
  have h_step_30822 : L / (finrank ℚ F : ℝ) ≤ aux_sym_4157.ht X := by
    rw [div_le_iff₀ h_step_21006, mul_comm]; linarith
  have h_step_47537 : (finrank ℚ F : ℝ) * (L / (finrank ℚ F : ℝ)) = L := by field_simp
  obtain ⟨c, h_step_15598, h_step_27052, h_step_19795⟩ := h_step_26780 F J h_step_9750 (fun _ => Real.exp (L / (finrank ℚ F : ℝ)))
    (fun _ => Real.exp_pos _) (by
      rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, ← Real.exp_nat_mul, h_step_47537, h_step_13604])
  obtain ⟨a, ha⟩ := h_step_25539 c h_step_15598
  have hcF : (c : F) ≠ 0 := by exact_mod_cast h_step_27052
  have aux_sym_9897 : 0 ≤ aux_sym_7133 F + L / (finrank ℚ F : ℝ) := by
    have := aux_le_lem_4227 (F := F); have := div_nonneg h_step_14704 h_step_21006.le; linarith
  have h_step_3605 : aux_sym_2211 c ≤ aux_sym_7133 F + L / (finrank ℚ F : ℝ) := by
    refine le_of_place_exp_lem_2 c _ aux_sym_9897 fun w => ?_
    rw [Real.exp_add]; exact h_step_19795 w
  have h_step_4609 : aux_sym_2211 a ≤ B + (aux_sym_7133 F + L / (finrank ℚ F : ℝ)) := by
    refine le_of_place_exp_lem_2 a _ (by linarith) fun w => ?_
    rw [ha, map_mul, Real.exp_add, Real.exp_add]
    exact mul_le_mul (hX w) (h_step_19795 w) (w.1.nonneg _) (Real.exp_pos _).le
  have hac : (a : F) / c = X := by rw [ha, mul_div_assoc, div_self hcF, mul_one]
  have aux_sym_4641 := h_step_14418 F a c h_step_27052
  rw [hac, hS] at aux_sym_4641
  have h_step_55249 := ideal_log_le_lem_7 (Ideal.span {a, c}) (by
    intro h; rw [Ideal.span_eq_bot] at h; exact h_step_27052 (h c (by simp)))
  have hneg : aux_sym_2211 (-a) = aux_sym_2211 a := (h_step_9538 F a a).2.2.1
  have hsub : aux_sym_2211 (c + -a) ≤ max (aux_sym_2211 c) (aux_sym_2211 (-a)) + 1 := (h_step_9538 F c (-a)).2.1
  have h_step_16341 : aux_sym_4393 c ≤ (finrank ℚ F : ℝ) * aux_sym_2211 c := ((h_step_9538 F c c).2.2.2.2.2.1 h_step_27052).2
  have h_step_49369 := mul_le_mul_of_nonneg_left h_step_3605 h_step_21006.le
  rw [mul_add, h_step_47537] at h_step_49369
  refine ⟨a, c, h_step_27052, ha, by linarith, by linarith, ?_, ?_, ?_⟩
  · rw [sub_eq_add_neg]
    rw [hneg] at hsub
    have : max (aux_sym_2211 c) (aux_sym_2211 a) ≤ aux_sym_4157.ht X + aux_sym_7133 F + B := max_le (by linarith) (by linarith)
    linarith
  · rw [mul_sub]; linarith
  · linarith
