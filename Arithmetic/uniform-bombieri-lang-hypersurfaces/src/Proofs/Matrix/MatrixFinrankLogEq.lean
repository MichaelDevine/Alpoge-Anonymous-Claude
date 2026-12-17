import Mathlib
import Proofs.NumberField.NumberFieldPlaceMatrixLe16
import Proofs.NumberField.NumberFieldPlacePoly5

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AuxNs604

namespace X

lemma aux_lem_3619 {L : Type} [Field L] {r : ℕ} (v : AbsoluteValue L ℝ)
    (M : Matrix (Fin r) (Fin r) L) : aux_sym_3781 v M = AuxNs111 v M := rfl

lemma log_le_lem_297 (r : ℕ) : Real.log (r.factorial : ℝ) ≤ r * Real.log r := by
  rcases Nat.eq_zero_or_pos r with h | h
  · subst h
    simp
  · rw [← Real.log_pow]
    exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos r)
      (by exact_mod_cast Nat.factorial_le_pow r)

lemma log_le_lem_100 {L : Type} [Field L] (v : AbsoluteValue L ℝ) (r : ℕ) :
    2 * Real.log (aux_sym_5702 v r) ≤ 2 * AuxStruct23.aux_sym_7170 v r := by
  by_cases aux_sym_6589 : IsNonarchimedean ⇑v
  · simp [aux_sym_5702, AuxStruct23.aux_sym_7170, aux_sym_6589]
  · have h1 : aux_sym_5702 v r = (r.factorial : ℝ) * (r : ℝ) ^ r := by simp [aux_sym_5702, aux_sym_6589]
    have h2 : AuxStruct23.aux_sym_7170 v r = 2 * r * Real.log r := by simp [AuxStruct23.aux_sym_7170, aux_sym_6589]
    rw [h1, h2]
    rcases Nat.eq_zero_or_pos r with h | h
    · subst h
      simp
    · have hf : (0 : ℝ) < r.factorial := by exact_mod_cast Nat.factorial_pos r
      have hp : (0 : ℝ) < (r : ℝ) ^ r := pow_pos (by exact_mod_cast h) r
      rw [Real.log_mul hf.ne' hp.ne', Real.log_pow]
      have := log_le_lem_297 r
      linarith

theorem aux_lem_7309 : AuxStruct23.aux_sym_8729 := by
  intro L _ v r r' S hS
  obtain ⟨g, hg, aux_sym_6395, hle⟩ := AuxNs604.aux_sym_8729 v S (Fintype.linearIndependent_iff.mpr fun d hd => by
    have hSd : S.mulVec d = 0 := by
      funext l
      have h := congrFun hd l
      simpa [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm] using h
    exact fun i => congrFun (hS d hSd) i)
  exact ⟨⟨g, hg⟩, aux_sym_6395, hle⟩

theorem aux_lem_11579 : AuxStruct23.aux_sym_5471 := by
  intro L _ v r r' M M' S T la la' a a' hM hM' hT aux_sym_3059 h_step_35270 ha hla h_step_43481
  have h := log_le_of_matrix_det_lem_4 v M M' S T la la' a a' hM hM' hT aux_sym_3059 h_step_35270 ha hla h_step_43481
  have hk := log_le_lem_100 v r
  rw [aux_lem_3619, aux_lem_3619]
  linarith

theorem aux_lem_6195 : AuxStruct23.aux_sym_5185 := by
  intro L _ _ r M hM
  obtain ⟨h1, h2⟩ := AuxNs604.aux_sym_5185 M hM
  have hl := log_le_lem_297 r
  have hn : (0 : ℝ) ≤ Module.finrank ℚ L := Nat.cast_nonneg _
  have hm := mul_le_mul_of_nonneg_left hl hn
  simp only [Fintype.card_fin] at h1 h2
  refine ⟨fun S => ?_, fun v => ?_⟩
  · have h := h1 S
    simp only [aux_lem_3619]
    linarith
  · have h := h2 v
    rw [aux_lem_3619]
    linarith

theorem aux_lem_18909 : AuxStruct23.aux_sym_9015 := by
  intro L aux_sym_3628 ι _ _ V V' g Z Z' h_step_29830 hg h_step_29256
  obtain ⟨z, z', c, hz, hz', hd, hd', H⟩ := AuxNs604.aux_sym_9015 V V' g Z Z' h_step_29830 hg h_step_29256
  refine ⟨z, z', c, hz, hz', hd, hd', fun v s t a a' hst ht ha hla h_step_43481 => ?_⟩
  have h := H v s t a a' hst ht ha hla h_step_43481
  have hk := log_le_lem_100 v (aux_sym_332 V Z)
  rw [aux_lem_3619, aux_lem_3619]
  linarith

end X

end AuxNs604
