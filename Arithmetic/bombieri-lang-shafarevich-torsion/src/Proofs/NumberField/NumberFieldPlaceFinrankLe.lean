import Proofs.NumberField.NumberFieldPlaceMvpoly2

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open NumberField

private lemma aux_le_lem_1985 {F : Type} [Field F] [NumberField F] (y : F) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ φ : F →+* ℂ, ‖φ y‖ ≤ B) : house y ≤ B := by
  rw [house_eq_sup']
  have : Finset.univ.sup' Finset.univ_nonempty (fun φ : F →+* ℂ => ‖φ y‖₊) ≤ ⟨B, hB⟩ :=
    Finset.sup'_le _ _ fun φ _ => (NNReal.coe_le_coe (r₂ := ⟨B, hB⟩)).mp (h φ)
  exact_mod_cast this

private lemma place_norm_eq_lem_2 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| = ∏ w : InfinitePlace F, w (x : F) ^ w.mult := by
  rw [InfinitePlace.prod_eq_abs_norm, ← Algebra.coe_norm_int]
  push_cast
  rfl

private lemma finrank_norm_le_of_number_field_lem_5 {F : Type} [Field F] [NumberField F] (x : 𝓞 F) (c : ℝ) (hc : 1 ≤ numberFieldFinrankExpDef_4 F * c)
    (hx : numberFieldPlaceDef_16 x c) :
    (numberFieldFinrankExpDef_4 F * c) ^ Module.finrank ℚ F ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| ∧
      |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ (3 * numberFieldFinrankExpDef_4 F * c) ^ Module.finrank ℚ F := by
  rw [place_norm_eq_lem_2, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum,
    ← Finset.prod_pow_eq_pow_sum]
  refine ⟨Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_,
    Finset.prod_le_prod₀ (fun w _ => by positivity) fun w _ => ?_⟩
  · exact pow_le_pow_left₀ (by linarith) (hx w).1 _
  · exact pow_le_pow_left₀ (by positivity) (hx w).2 _

theorem aux_lem_5738 : numberFieldRingHomComplexDef_15 := by
  intro F _ _ x c hc hx
  have hB : (0 : ℝ) ≤ 3 * numberFieldFinrankExpDef_4 F * c := by linarith
  have hconj : ∀ φ : F →+* ℂ, ‖φ x‖ ≤ 3 * numberFieldFinrankExpDef_4 F * c := fun φ => by
    rw [← InfinitePlace.apply]
    exact (hx _).2
  have h_step_6378 : house (x : F) ≤ 3 * numberFieldFinrankExpDef_4 F * c := aux_le_lem_1985 _ hB hconj
  obtain ⟨hlo, hhi⟩ := finrank_norm_le_of_number_field_lem_5 x c hc hx
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hN1 : 1 ≤ |((Algebra.norm ℤ x : ℤ) : ℝ)| := le_trans (one_le_pow₀ hc) hlo
  have aux_sym_2101 : aux_sym_5167.aux_sym_17 (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
    simp only [aux_sym_5167.aux_sym_17, max_eq_right hN1]
  refine ⟨fun φ => ?_, h_step_6378, ?_, ?_⟩
  · refine h_step_6378.trans ?_
    have := (hx (InfinitePlace.mk φ)).1
    rw [InfinitePlace.apply] at this
    linarith
  · rw [aux_sym_5167.aux_sym_10058.aux_sym_4393, aux_sym_2101, le_div_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hlo
  · rw [aux_sym_5167.aux_sym_10058.aux_sym_4393, aux_sym_2101, div_le_iff₀ hd, mul_comm, ← Real.log_pow]
    exact Real.log_le_log (by positivity) hhi

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
