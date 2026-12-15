import Proofs.WittSubspace.Data2Log42

noncomputable section
namespace Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
open NumberField Module Arithmetic2.WittSubspaceNs70 Arithmetic2.AllDegreesForm
open scoped nonZeroDivisors

namespace WittSubspaceNs822
variable {F : Type} [Field F] [NumberField F]

theorem inf_place_log_le_lem (x : F) {B : ℝ} (hB : 0 ≤ B) (h : ∀ w : InfinitePlace F, w x ≤ B) :
    house x ≤ B := by
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ => ?_
  have := h (InfinitePlace.mk φ)
  rwa [InfinitePlace.apply, ← NumberField.canonicalEmbedding.apply_at] at this

theorem inf_place_le_lem_24 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  unfold house
  rw [← NumberField.canonicalEmbedding.apply_at]
  exact norm_le_pi_norm _ _

theorem inf_place_log_le_lem_4 (w : InfinitePlace F) (a b c : F) : w (a - b * c) ≤ w a + w b * w c := by
  simp only [← InfinitePlace.norm_embedding_eq, map_sub, map_mul]
  exact (norm_sub_le _ _).trans (by rw [norm_mul])

theorem log_le_lem_598 (x : 𝓞 F) {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : logHeightFinrankDef_2 x ≤ Real.log B :=
  Real.log_le_log (lt_of_lt_of_le one_pos (le_max_left _ _)) (max_le hB h)

theorem log_le_lem_1014 (x y : 𝓞 F) {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B * max 1 (house (y : F))) :
    logHeightFinrankDef_2 x ≤ Real.log B + logHeightFinrankDef_2 y := by
  have hy : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
  calc logHeightFinrankDef_2 x ≤ Real.log (B * max 1 (house (y : F))) :=
        log_le_lem_598 x (one_le_mul_of_one_le_of_one_le hB hy) h
    _ = Real.log B + logHeightFinrankDef_2 y := Real.log_mul (by linarith) (by linarith)

theorem inf_place_prop_of_ideal_norm_ideal_lem (x y : 𝓞 F) (hx : x ≠ 0) (hμ : 0 < finrankExpDef_4 F)
    (hN : Real.log (Ideal.absNorm (Ideal.span {x, y}) : ℝ) ≤ finrank ℚ F * logDef_42 F) :
    ((Ideal.span {x, y} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) ≠ 0 ∧
      ((FractionalIdeal.absNorm ((Ideal.span {x, y} : Ideal (𝓞 F)) : FractionalIdeal (𝓞 F)⁰ F) : ℚ) : ℝ) ≤
        ∏ w : InfinitePlace F, (3 * finrankExpDef_4 F) ^ w.mult := by
  refine ⟨?_, ?_⟩
  · rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
    intro h
    have hmem : x ∈ (Ideal.span {x, y} : Ideal (𝓞 F)) := Ideal.subset_span (by simp)
    rw [h, Ideal.mem_bot] at hmem
    exact hx hmem
  · rw [FractionalIdeal.coeIdeal_absNorm, Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
    push_cast
    rcases (Nat.cast_nonneg (α := ℝ) (Ideal.absNorm (Ideal.span {x, y}))).eq_or_lt with h0 | hpos
    · rw [← h0]; positivity
    · calc ((Ideal.absNorm (Ideal.span {x, y}) : ℕ) : ℝ) ≤ Real.exp (finrank ℚ F * logDef_42 F) :=
            (Real.log_le_iff_le_exp hpos).1 hN
        _ = (3 * finrankExpDef_4 F) ^ finrank ℚ F := by
            rw [logDef_42, ← Real.log_pow, Real.exp_log (by positivity)]

end WittSubspaceNs822

open WittSubspaceNs822 in
theorem witt_subspace_le_lem_1078 (hB : InfPlaceIdealNormIdealStruct18) (hR : InfPlaceStruct2) (hC : FinrankLogStruct8) : WittSubspaceNs822 := by
  intro F _ _ x y hx hx1 hN
  have hμ : 2 ≤ finrankExpDef_4 F := (hC F).2.1
  obtain ⟨hI0, hnorm⟩ := inf_place_prop_of_ideal_norm_ideal_lem x y hx (by linarith) hN
  obtain ⟨u, h_mem_hyp_2442, hu⟩ := hB F _ (fun _ => 3 * finrankExpDef_4 F) hI0 (fun _ => by positivity) hnorm
  obtain ⟨M, hMI, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 h_mem_hyp_2442
  obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.1 hMI
  obtain ⟨c, hc⟩ := hR F t x hx
  set μ := finrankExpDef_4 F with h_step_hyp_50600
  have hM : ∀ w : InfinitePlace F, 3 * μ ^ 2 ≤ w (M : F) ∧ w (M : F) ≤ 9 * μ ^ 2 := fun w => by
    have := hu w
    exact ⟨by nlinarith [this.1], by nlinarith [this.2]⟩
  have hℓ : logDef_42 F = Real.log (3 * μ) := rfl
  refine ⟨s + c * y, t - c * x, M, by rw [← hst]; ring, ?_, ?_, ?_, ?_⟩
  · obtain ⟨w₀⟩ : Nonempty (InfinitePlace F) := inferInstance
    rintro rfl
    have := (hM w₀).1
    simp only [map_zero] at this
    nlinarith
  · have h_eq_hyp_32 : house (M : F) ≤ (3 * μ) ^ 2 :=
      inf_place_log_le_lem _ (by positivity) fun w => (hM w).2.trans (by nlinarith)
    calc logHeightFinrankDef_2 M ≤ Real.log ((3 * μ) ^ 2) := log_le_lem_598 M (one_le_pow₀ (by linarith)) h_eq_hyp_32
      _ = 2 * logDef_42 F := by rw [Real.log_pow, hℓ]; norm_num
  · have ht : house (((t - c * x : 𝓞 F)) : F) ≤ (3 * μ) * max 1 (house (x : F)) :=
      inf_place_log_le_lem _ (by positivity) fun w => (hc w).trans (by
        have h1 : w (x : F) ≤ max 1 (house (x : F)) := (inf_place_le_lem_24 w _).trans (le_max_right _ _)
        have h2 : (1 : ℝ) ≤ max 1 (house (x : F)) := le_max_left _ _
        nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ μ)])
    have := log_le_lem_1014 (t - c * x) x (by linarith) ht
    rw [hℓ]; linarith
  · have key : ∀ w : InfinitePlace F, w ((s + c * y : 𝓞 F) : F) ≤ 9 * μ ^ 2 + μ * w (y : F) := fun w => by
      have e : ((s + c * y : 𝓞 F) : F) * (x : F) = (M : F) - ((t - c * x : 𝓞 F) : F) * (y : F) := by
        rw [← hst]; push_cast; ring
      have hmul : w (((s + c * y : 𝓞 F) : F) * (x : F)) =
          w ((s + c * y : 𝓞 F) : F) * w (x : F) := by
        simp only [← InfinitePlace.norm_embedding_eq, map_mul]
      have hy0 : 0 ≤ w (y : F) := (norm_nonneg _).trans_eq (InfinitePlace.norm_embedding_eq w _)
      have h1 : w ((s + c * y : 𝓞 F) : F) * w (x : F) ≤ 9 * μ ^ 2 + μ * w (x : F) * w (y : F) := by
        rw [← hmul, e]
        refine (inf_place_log_le_lem_4 w _ _ _).trans ?_
        nlinarith [(hM w).2, mul_le_mul_of_nonneg_right (hc w) hy0]
      have h_eq_hyp_7864 := hx1 w
      rcases le_or_gt (w ((s + c * y : 𝓞 F) : F) - μ * w (y : F)) 0 with h | h
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left h_eq_hyp_7864 h.le]
    have hs : house (((s + c * y : 𝓞 F)) : F) ≤ (3 * μ) ^ 3 * max 1 (house (y : F)) := by
      refine inf_place_log_le_lem _ (by positivity) fun w => (key w).trans ?_
      have h1 : w (y : F) ≤ max 1 (house (y : F)) := (inf_place_le_lem_24 w _).trans (le_max_right _ _)
      have h2 : (1 : ℝ) ≤ max 1 (house (y : F)) := le_max_left _ _
      calc 9 * μ ^ 2 + μ * w (y : F) ≤ (9 * μ ^ 2 + μ) * max 1 (house (y : F)) := by
            nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ μ)]
        _ ≤ (3 * μ) ^ 3 * max 1 (house (y : F)) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    have := log_le_lem_1014 (s + c * y) y (one_le_pow₀ (by linarith)) hs
    rw [Real.log_pow, ← hℓ] at this
    push_cast at this
    linarith

end Arithmetic2.AllDegreesForm.PolynomialRingsNs232.Data2
