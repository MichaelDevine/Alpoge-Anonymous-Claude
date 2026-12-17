import Proofs.NumberField.NumberFieldPlaceMvpoly2

open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
open aux_sym_4249 NumberField aux_sym_349

namespace AuxNs1492

variable {F : Type} [Field F] [NumberField F]

theorem aux_le_lem_7098 : 2 ≤ numberFieldFinrankExpDef_4 F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hr : 0 ≤ numberFieldFinrankLogDef_102 F :=
    div_nonneg (Real.log_nonneg hD) (by positivity)
  have he : 1 ≤ Real.exp (numberFieldFinrankLogDef_102 F) := Real.one_le_exp hr
  unfold numberFieldFinrankExpDef_4
  nlinarith [one_le_pow₀ (n := 2) hd]

theorem aux_le_lem_7951 (x : 𝓞 F) : 0 ≤ aux_sym_4393 x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (by positivity)

theorem norm_ne_zero_lem_7 {x : 𝓞 F} (hx : x ≠ 0) : Algebra.norm ℤ x ≠ 0 := by
  intro h
  have h' : Algebra.norm ℚ (x : F) = 0 := by
    rw [← Algebra.coe_norm_int, h, Int.cast_zero]
  exact hx (by simpa using (Algebra.norm_eq_zero_iff (R := ℚ)).mp h')

theorem norm_log_eq_lem_8 {x : 𝓞 F} (hx : x ≠ 0) :
    aux_sym_17 (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  unfold aux_sym_17
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs (norm_ne_zero_lem_7 hx)

theorem aux_eq_lem_8673 {a b : 𝓞 F} (ha : a ≠ 0) (hb : b ≠ 0) :
    aux_sym_4393 (a * b) = aux_sym_4393 a + aux_sym_4393 b := by
  unfold aux_sym_4393
  rw [norm_log_eq_lem_8 (mul_ne_zero ha hb), norm_log_eq_lem_8 ha, norm_log_eq_lem_8 hb, ← add_div, map_mul, Int.cast_mul,
    abs_mul, Real.log_mul]
  · exact abs_ne_zero.mpr (by exact_mod_cast norm_ne_zero_lem_7 ha)
  · exact abs_ne_zero.mpr (by exact_mod_cast norm_ne_zero_lem_7 hb)

theorem finrank_norm_le_lem_2 (x : 𝓞 F) :
    |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ house (x : F) ^ Module.finrank ℚ F := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hd : 0 < Module.finrank ℚ F := Module.finrank_pos
  have hN : |((Algebra.norm ℤ x : ℤ) : ℝ)| = ‖Algebra.norm ℚ (x : F)‖ := by
    rw [← Algebra.coe_norm_int, ← Rat.norm_cast_real, Real.norm_eq_abs, Rat.cast_intCast]
  rw [hN]
  calc ‖Algebra.norm ℚ (x : F)‖ ≤ ‖σ x‖ * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        norm_norm_le_norm_mul_house_pow _ σ
    _ ≤ house (x : F) * house (x : F) ^ (Module.finrank ℚ F - 1) :=
        mul_le_mul_of_nonneg_right (norm_embedding_le_house _ σ) (pow_nonneg (house_nonneg _) _)
    _ = house (x : F) ^ Module.finrank ℚ F := by
        rw [← pow_succ', Nat.sub_add_cancel hd]

theorem aux_le_lem_10065 (x : 𝓞 F) : aux_sym_4393 x ≤ aux_sym_2211 x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold aux_sym_4393 aux_sym_17 aux_sym_2211
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((finrank_norm_le_lem_2 x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem le_of_place_lem_115 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem aux_le_lem_1985 {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem aux_le_lem_2355 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : aux_sym_2211 x ≤ Real.log B :=
  Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem exp_log_eq_lem_3 {c : ℝ} (hc : 0 < c) (t : ℝ) : Real.log (c * Real.exp t) = Real.log c + t := by
  rw [Real.log_mul hc.ne' (Real.exp_pos t).ne', Real.log_exp]

end AuxNs1492

open AuxNs1492 in
theorem aux_lem_24272 (h₁ : numberFieldDef_130) (h₂ : numberFieldRingHomComplexDef_15) : numberFieldRingHomComplexDef_3 := by
  intro F _ _ u hu
  obtain ⟨v, aux_sym_6589, hU⟩ := h₁ F u hu
  obtain ⟨V, hV, hM⟩ := h₁ F v aux_sym_6589
  have hμ : 2 ≤ numberFieldFinrankExpDef_4 F := aux_le_lem_7098
  have hcu : 1 ≤ Real.exp (aux_sym_4393 u) := Real.one_le_exp (aux_le_lem_7951 u)
  have h_step_8070 : 1 ≤ Real.exp (aux_sym_4393 v) := Real.one_le_exp (aux_le_lem_7951 v)
  obtain ⟨h_step_35108, h_step_19085, h_step_8077, h_step_23064⟩ := h₂ F (u * v) _ (by nlinarith) hU
  obtain ⟨-, h_step_29749, -, h_step_29218⟩ := h₂ F (v * V) _ (by nlinarith) hM
  have hμ0 : 0 < numberFieldFinrankExpDef_4 F := by linarith
  have h_step_38136 : aux_sym_4393 v ≤ Real.log (3 * numberFieldFinrankExpDef_4 F) := by
    have := h_step_23064
    rw [aux_eq_lem_8673 hu aux_sym_6589, exp_log_eq_lem_3 (by positivity)] at this
    linarith
  have h_step_47431 : Real.exp (aux_sym_4393 v) ≤ 3 * numberFieldFinrankExpDef_4 F := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * numberFieldFinrankExpDef_4 F)]
    exact Real.exp_le_exp.mpr h_step_38136
  have h_step_43791 : 3 * numberFieldFinrankExpDef_4 F * Real.exp (aux_sym_4393 v) ≤ 9 * numberFieldFinrankExpDef_4 F ^ 2 := by nlinarith
  have aux_sym_5417 : Real.log (3 * numberFieldFinrankExpDef_4 F) ≤ Real.log (9 * numberFieldFinrankExpDef_4 F) :=
    Real.log_le_log (by positivity) (by linarith)
  refine ⟨u * v, V, v * V, by ring, mul_ne_zero aux_sym_6589 hV, h_step_35108, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [exp_log_eq_lem_3 hμ0] at h_step_8077
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ numberFieldFinrankExpDef_4 F)
    linarith
  ·
    have h := aux_le_lem_2355 (by nlinarith) h_step_19085
    rw [exp_log_eq_lem_3 (by positivity)] at h
    linarith [aux_le_lem_10065 u]
  ·
    set m := max 1 (house (u : F)) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have h_step_11801 : ∀ w : InfinitePlace F, w (V : F) ≤ 9 * numberFieldFinrankExpDef_4 F * m := by
      intro w
      have h_step_46199 := (hU w).1
      have h_step_49038 := (hM w).2
      have hwu : w (u : F) ≤ m := (le_of_place_lem_115 w _).trans (le_max_right _ _)
      have hwv : 0 ≤ w (v : F) := AbsoluteValue.nonneg _ _
      have hwV : 0 ≤ w (V : F) := AbsoluteValue.nonneg _ _
      push_cast at h_step_46199 h_step_49038
      rw [map_mul] at h_step_46199 h_step_49038
      have h1 : numberFieldFinrankExpDef_4 F ≤ m * w (v : F) := by nlinarith [mul_le_mul_of_nonneg_right hwu hwv]
      have h2 : numberFieldFinrankExpDef_4 F * w (V : F) ≤ numberFieldFinrankExpDef_4 F * (9 * numberFieldFinrankExpDef_4 F * m) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hwV]
      exact le_of_mul_le_mul_left h2 hμ0
    have h := aux_le_lem_2355 (by nlinarith) (aux_le_lem_1985 h_step_11801)
    rw [Real.log_mul (by positivity) (by positivity)] at h
    exact h.trans_eq (add_comm _ _)
  · exact aux_le_lem_2355 (by nlinarith) (h_step_29749.trans h_step_43791)
  · exact h_step_29218.trans (Real.log_le_log (by positivity) h_step_43791)

end aux_sym_5167.aux_sym_10058.AuxNs5223.AuxNs42
