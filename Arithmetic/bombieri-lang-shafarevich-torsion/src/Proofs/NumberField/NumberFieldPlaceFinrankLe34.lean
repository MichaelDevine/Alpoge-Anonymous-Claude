import Proofs.WittVector.WittNumberFieldPlace2
import Proofs.NumberField.NumberFieldFinrankRingHomLe
import Proofs.Measure.MeasureNumberFieldPlace5
import Proofs.NumberField.NumberFieldPlaceFinrankLe21
import Proofs.NumberField.NumberFieldPlaceFinrankLe33

noncomputable section
namespace aux_sym_5167.V.aux_sym_309
open NumberField Module aux_sym_5167.aux_sym_349 aux_sym_5167.F aux_sym_4157

theorem aux_le_lem_7866 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) : ht (x : F) ≤ aux_sym_2211 x := by
  have h := aux_lem_19110 F x 1 one_ne_zero
  have h_step_26873 : Ideal.span ({x, 1} : Set (𝓞 F)) = ⊤ :=
    Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp)) isUnit_one
  have hN : aux_sym_4393 (1 : 𝓞 F) = 0 := by simp [aux_sym_4393]
  rw [h_step_26873, Ideal.absNorm_top, hN] at h
  have h1 : ((1 : 𝓞 F) : F) = 1 := rfl
  rw [h1, div_one] at h
  simp only [Nat.cast_one, Real.log_one, add_zero, zero_add] at h
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hle : ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w (x : F))) ≤
      ∑ w : InfinitePlace F, (w.mult : ℝ) * aux_sym_2211 x := by
    refine Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ?_ (by positivity)
    unfold aux_sym_2211
    exact Real.log_le_log (by positivity) (max_le_max le_rfl (le_of_place_lem_82 w _))
  rw [← Finset.sum_mul, place_finrank_eq_lem_11] at hle
  have : (finrank ℚ F : ℝ) * ht (x : F) ≤ finrank ℚ F * aux_sym_2211 x := h ▸ hle
  exact le_of_mul_le_mul_left this hd

theorem norm_eq_lem_63 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (hx : x ≠ 0) :
    aux_sym_17 (Algebra.norm ℤ x) = aux_sym_4393 x := by
  unfold aux_sym_17 aux_sym_4393
  rw [max_eq_right (NumberFieldFinrankNs4.aux_le_lem_6866 x hx)]

theorem aux_lem_23513 : numberFieldPlaceDef_4 := by
  intro F _ _
  refine ⟨aux_le_lem_1355, fun x y => ?_⟩
  obtain ⟨hmul, aux_sym_1264, hneg, hnn, aux_sym_2075, hnorm, -, hint⟩ := aux_lem_7820 F x y
  refine ⟨hmul, aux_sym_1264, hneg, hnn, aux_sym_2075, aux_le_lem_7866 x, ?_, ?_, ?_, fun n => (hint n).1⟩
  · by_cases hx : x = 0
    · subst hx
      have : (0 : ℝ) ≤ finrank ℚ F * aux_sym_2211 (0 : 𝓞 F) := mul_nonneg (by positivity) hnn
      simpa [aux_sym_17] using this
    · rw [norm_eq_lem_63 x hx]
      exact (hnorm hx).2
  · intro hx
    rw [norm_eq_lem_63 x hx, place_log_eq_lem_5 x hx]
  · intro L hL
    refine ⟨fun h w => ?_, le_of_place_exp_lem_7 hL⟩
    have h1 : w (x : F) ≤ Real.exp (aux_sym_2211 x) := by
      unfold aux_sym_2211
      rw [Real.exp_log (by positivity)]
      exact (le_of_place_lem_82 w _).trans (le_max_right _ _)
    exact h1.trans (Real.exp_le_exp.2 h)

theorem aux_lem_29169 : numberFieldPlaceIdealDef_8 := aux_lem_23573

end aux_sym_5167.V.aux_sym_309
