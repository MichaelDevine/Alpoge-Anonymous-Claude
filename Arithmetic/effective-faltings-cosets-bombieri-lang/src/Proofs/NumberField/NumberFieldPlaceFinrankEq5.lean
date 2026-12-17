module

public import Proofs.NumberField.NumberFieldPlaceFinrank13

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs278
open aux_sym_5167.V.aux_sym_309 NumberField Module aux_sym_4157
open aux_sym_5167.aux_sym_349 (aux_sym_2211 aux_sym_7133)

private lemma log_eq_lem_77 (n : ℤ) (hn : n ≠ 0) : aux_sym_17 n = Real.log (n.natAbs : ℝ) := by
  unfold aux_sym_17
  have h1 : (1 : ℝ) ≤ (n.natAbs : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Int.natAbs_ne_zero.mpr hn)
  rw [Nat.cast_natAbs, Int.cast_abs] at h1 ⊢
  rw [max_eq_right h1]

private lemma aux_le_lem_6866 {F : Type} [Field F] [NumberField F] {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) :
    (1 : ℝ) ≤ (Ideal.absNorm I : ℝ) := by
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Ideal.absNorm_eq_zero_iff.not.mpr hI)

private lemma place_finrank_eq_of_number_field_lem_7 (F : Type) [Field F] [NumberField F] :
    ∑ w : InfinitePlace F, (w.mult : ℝ) = finrank ℚ F := by
  exact_mod_cast InfinitePlace.sum_mult_eq

theorem aux_lem_27842 : auxDef_7077 := by
  intro aux_sym_8186 aux_sym_4647 d φ _
  refine ⟨2 * d ^ 2 + 2 * d + 1, ?_⟩
  intro F _ _ hd L₀ L H h_step_39855 h_step_44809 h_step_8726
  obtain ⟨hD1, hx⟩ := aux_sym_8186 F
  have h_step_21006 : (0 : ℝ) < d := by rw [← hd]; exact_mod_cast Module.finrank_pos
  have hH : 1 ≤ H := hD1.trans h_step_44809
  set gg := Ideal.span (insert L₀ (Set.range L))
  have hle : Ideal.span {L₀} ≤ gg := Ideal.span_mono (by simp)
  obtain ⟨aux_sym_10153, h_step_22072⟩ := Ideal.dvd_iff_le.mpr hle
  have h_step_15472 : Ideal.span {L₀} ≠ ⊥ := by simpa using h_step_39855
  have h_step_55863 : aux_sym_10153 ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at h_step_22072; exact h_step_15472 h_step_22072
  have h_step_26371 : gg ≠ ⊥ := by intro h; rw [h, Ideal.bot_mul] at h_step_22072; exact h_step_15472 h_step_22072
  have aux_sym_1930 : Algebra.norm ℤ L₀ ≠ 0 := by simpa using h_step_39855
  have hsplit : aux_sym_17 (Algebra.norm ℤ L₀) = Real.log (Ideal.absNorm gg) + Real.log (Ideal.absNorm aux_sym_10153) := by
    rw [log_eq_lem_77 _ aux_sym_1930, ← Ideal.absNorm_span_singleton, h_step_22072, map_mul, Nat.cast_mul,
      Real.log_mul (by linarith [aux_le_lem_6866 h_step_26371]) (by linarith [aux_le_lem_6866 h_step_55863])]
  have h_step_56101 : 0 ≤ Real.log (Ideal.absNorm gg) := Real.log_nonneg (aux_le_lem_6866 h_step_26371)
  have h_step_48008 : 0 ≤ Real.log (Ideal.absNorm aux_sym_10153) := Real.log_nonneg (aux_le_lem_6866 h_step_55863)
  have h_step_40109 : aux_sym_17 (Algebra.norm ℤ L₀) ≤ d * H := by
    have := (hx L₀ L₀).2.2.2.2.2.2.1
    rw [hd] at this
    nlinarith
  set t : InfinitePlace F → ℝ := fun _ => Real.log (Ideal.absNorm aux_sym_10153) / d
  have h_step_43950 : ∑ w : InfinitePlace F, (w.mult : ℝ) * t w = Real.log (Ideal.absNorm aux_sym_10153) := by
    simp only [t, ← Finset.sum_mul, place_finrank_eq_of_number_field_lem_7, hd]
    field_simp
  obtain ⟨U, h_step_13261, h_step_23455, hUt⟩ := aux_sym_4647 F aux_sym_10153 h_step_55863 t h_step_43950.ge
  rw [hd] at hUt
  have h_step_9845 : ∀ w, t w ≤ H := fun w => by
    simp only [t]
    rw [div_le_iff₀ h_step_21006]
    linarith
  have h_step_41299 : (U : F) ≠ 0 := by exact_mod_cast h_step_23455
  have h_step_46089 : aux_sym_2211 U ≤ (2 * d + 1) * H := by
    rw [(hx U U).2.2.2.2.2.2.2.2.1 _ (by positivity)]
    intro w
    rw [← Real.log_le_iff_le_exp (InfinitePlace.pos_iff.mpr h_step_41299)]
    have := (abs_le.mp (hUt w)).2
    nlinarith [h_step_9845 w]
  have h_step_32336 : aux_sym_17 (Algebra.norm ℤ U) = ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (U : F)) :=
    (hx U U).2.2.2.2.2.2.2.1 h_step_23455
  have h_step_55037 : aux_sym_17 (Algebra.norm ℤ U) ≤ Real.log (Ideal.absNorm aux_sym_10153) + 2 * d ^ 2 * aux_sym_7133 F := by
    rw [h_step_32336, ← h_step_43950]
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (U : F)) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w + 2 * d * aux_sym_7133 F) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hUt w)).2])
        (by positivity)
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, place_finrank_eq_of_number_field_lem_7, hd] at this
    nlinarith
  have h_step_8077 : Real.log (Ideal.absNorm aux_sym_10153) ≤ aux_sym_17 (Algebra.norm ℤ U) + 2 * d ^ 2 * aux_sym_7133 F := by
    rw [h_step_32336, ← h_step_43950]
    have : ∑ w : InfinitePlace F, (w.mult : ℝ) * (t w - 2 * d * aux_sym_7133 F) ≤
        ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (w (U : F)) :=
      Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hUt w)).1])
        (by positivity)
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, place_finrank_eq_of_number_field_lem_7, hd] at this
    nlinarith
  have hUle : Ideal.span {U} ≤ aux_sym_10153 := (Ideal.span_singleton_le_iff_mem aux_sym_10153).mpr h_step_13261
  obtain ⟨mm, hmm⟩ := Ideal.dvd_iff_le.mpr hUle
  have h_step_3315 : Ideal.span {U} ≠ ⊥ := by simpa using h_step_23455
  have h_step_13540 : mm ≠ ⊥ := by rintro rfl; rw [Ideal.mul_bot] at hmm; exact h_step_3315 hmm
  have h_step_25206 : Algebra.norm ℤ U ≠ 0 := by simpa using h_step_23455
  have h_step_25524 : Real.log (Ideal.absNorm mm) ≤ 2 * d ^ 2 * aux_sym_7133 F := by
    have h_step_25294 : aux_sym_17 (Algebra.norm ℤ U) = Real.log (Ideal.absNorm aux_sym_10153) + Real.log (Ideal.absNorm mm) := by
      rw [log_eq_lem_77 _ h_step_25206, ← Ideal.absNorm_span_singleton, hmm, map_mul, Nat.cast_mul,
        Real.log_mul (by linarith [aux_le_lem_6866 h_step_55863]) (by linarith [aux_le_lem_6866 h_step_13540])]
    linarith
  set M : 𝓞 F := ((Ideal.absNorm mm : ℤ) : 𝓞 F)
  have h_step_19325 : M ∈ mm := by simp only [M, Int.cast_natCast]; exact Ideal.absNorm_mem mm
  have aux_sym_7333 : M ≠ 0 := by
    simp only [M, Int.cast_natCast, ne_eq, Nat.cast_eq_zero]
    exact Ideal.absNorm_eq_zero_iff.not.mpr h_step_13540
  have h_step_31978 : aux_sym_2211 M = Real.log (Ideal.absNorm mm) := by
    rw [(hx M M).2.2.2.2.2.2.2.2.2, log_eq_lem_77 _ (by exact_mod_cast Ideal.absNorm_eq_zero_iff.not.mpr h_step_13540)]
    simp
  have hmul : M * L₀ ∈ Ideal.span {U} * gg := by
    have heq : mm * Ideal.span {L₀} = Ideal.span {U} * gg := by rw [h_step_22072, hmm]; ring
    rw [← heq]
    exact Ideal.mul_mem_mul h_step_19325 (Ideal.mem_span_singleton_self L₀)
  obtain ⟨x, h_step_25313, hUx⟩ := Ideal.mem_span_singleton_mul.mp hmul
  have h_step_41908 : 0 ≤ aux_sym_7133 F := by linarith
  refine ⟨U, M, x, h_step_23455, aux_sym_7333, ?_, ?_, h_step_25313, hUx.symm, ?_⟩
  · nlinarith
  · rw [h_step_31978]; nlinarith
  · rw [hsplit]; nlinarith

end aux_sym_5167.AuxNs105.aux_sym_5681.AuxNs278
