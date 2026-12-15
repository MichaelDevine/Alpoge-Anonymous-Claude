import Proofs.WittSubspace.WittSubspaceNs10InfPlaceIdeal

open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
open PlacedTensorLiouville NumberField WittSubspaceNs70

namespace WittSubspaceNs224

variable {F : Type} [Field F] [NumberField F]

theorem finrank_le_lem_226 : 2 ≤ finrankExpDef_2 F := by
  have hd : (1 : ℝ) ≤ Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hD : (1 : ℝ) ≤ |(discr F : ℝ)| := by
    exact_mod_cast Int.one_le_abs (discr_ne_zero F)
  have hr : 0 ≤ discrFinrankLogDef_4 F :=
    div_nonneg (Real.log_nonneg hD) (by positivity)
  have he : 1 ≤ Real.exp (discrFinrankLogDef_4 F) := Real.one_le_exp hr
  unfold finrankExpDef_2
  nlinarith [one_le_pow₀ (n := 2) hd]

theorem log_ne_zero_lem_22 (x : 𝓞 F) : 0 ≤ logNorm x :=
  div_nonneg (Real.log_nonneg (le_max_left _ _)) (by positivity)

theorem witt_subspace_ne_zero_lem_192 {x : 𝓞 F} (hx : x ≠ 0) : Algebra.norm ℤ x ≠ 0 := by
  intro h
  have h' : Algebra.norm ℚ (x : F) = 0 := by
    rw [← Algebra.coe_norm_int, h, Int.cast_zero]
  exact hx (by simpa using (Algebra.norm_eq_zero_iff (R := ℚ)).mp h')

theorem log_abs_eq_lem_14 {x : 𝓞 F} (hx : x ≠ 0) :
    artinGaloisDef (Algebra.norm ℤ x) = Real.log |((Algebra.norm ℤ x : ℤ) : ℝ)| := by
  unfold artinGaloisDef
  rw [max_eq_right]
  exact_mod_cast Int.one_le_abs (witt_subspace_ne_zero_lem_192 hx)

theorem witt_subspace_eq_lem_1854 {a b : 𝓞 F} (ha : a ≠ 0) (hb : b ≠ 0) :
    logNorm (a * b) = logNorm a + logNorm b := by
  unfold logNorm
  rw [log_abs_eq_lem_14 (mul_ne_zero ha hb), log_abs_eq_lem_14 ha, log_abs_eq_lem_14 hb, ← add_div, map_mul, Int.cast_mul,
    abs_mul, Real.log_mul]
  · exact abs_ne_zero.mpr (by exact_mod_cast witt_subspace_ne_zero_lem_192 ha)
  · exact abs_ne_zero.mpr (by exact_mod_cast witt_subspace_ne_zero_lem_192 hb)

theorem finrank_abs_le_lem_4 (x : 𝓞 F) :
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

theorem finrank_le_lem_330 (x : 𝓞 F) : logNorm x ≤ logHeightFinrankDef_2 x := by
  have hd : (0 : ℝ) < Module.finrank ℚ F := by exact_mod_cast Module.finrank_pos
  unfold logNorm artinGaloisDef logHeightFinrankDef_2
  rw [div_le_iff₀ hd]
  have hle : max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)| ≤ max 1 (house (x : F)) ^ Module.finrank ℚ F :=
    max_le (one_le_pow₀ (le_max_left _ _))
      ((finrank_abs_le_lem_4 x).trans (pow_le_pow_left₀ (house_nonneg _) (le_max_right _ _) _))
  calc Real.log (max 1 |((Algebra.norm ℤ x : ℤ) : ℝ)|)
      ≤ Real.log (max 1 (house (x : F)) ^ Module.finrank ℚ F) :=
        Real.log_le_log (lt_max_of_lt_left one_pos) hle
    _ = Real.log (max 1 (house (x : F))) * Module.finrank ℚ F := by
        rw [Real.log_pow, mul_comm]

theorem inf_place_le_lem_24 (w : InfinitePlace F) (x : F) : w x ≤ house x := by
  rw [← InfinitePlace.norm_embedding_eq]
  exact norm_embedding_le_house x _

theorem witt_subspace_le_of_inf_place_lem_12 {x : F} {B : ℝ} (h : ∀ w : InfinitePlace F, w x ≤ B) : house x ≤ B := by
  obtain ⟨σ⟩ : Nonempty (F →+* ℂ) := inferInstance
  have hB : 0 ≤ B := (AbsoluteValue.nonneg _ _).trans (h (InfinitePlace.mk σ))
  unfold house
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun φ => ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _

theorem log_exp_le_lem_52 {x : 𝓞 F} {B : ℝ} (hB : 1 ≤ B) (h : house (x : F) ≤ B) : logHeightFinrankDef_2 x ≤ Real.log B :=
  Real.log_le_log (lt_max_of_lt_left one_pos) (max_le hB h)

theorem log_exp_eq_lem_2 {c : ℝ} (hc : 0 < c) (t : ℝ) : Real.log (c * Real.exp t) = Real.log c + t := by
  rw [Real.log_mul hc.ne' (Real.exp_pos t).ne', Real.log_exp]

end WittSubspaceNs224

open WittSubspaceNs224 in
theorem witt_subspace_eq_lem_2600 (h₁ : ExpStruct26) (h₂ : LogNormStruct4) : LogNormStruct := by
  intro F _ _ u hu
  obtain ⟨v, core_arithmetic_eq_lem_15176, hU⟩ := h₁ F u hu
  obtain ⟨V, hV, hM⟩ := h₁ F v core_arithmetic_eq_lem_15176
  have hμ : 2 ≤ finrankExpDef_2 F := finrank_le_lem_226
  have hcu : 1 ≤ Real.exp (logNorm u) := Real.one_le_exp (log_ne_zero_lem_22 u)
  have h_exp_le_hyp_16 : 1 ≤ Real.exp (logNorm v) := Real.one_le_exp (log_ne_zero_lem_22 v)
  obtain ⟨h_step_hyp_39754, h_le_hyp_5316, h_log_hyp_72, h_step_hyp_26092⟩ := h₂ F (u * v) _ (by nlinarith) hU
  obtain ⟨-, h_step_hyp_33772, -, h_step_hyp_33158⟩ := h₂ F (v * V) _ (by nlinarith) hM
  have hμ0 : 0 < finrankExpDef_2 F := by linarith
  have h_log_le_hyp_782 : logNorm v ≤ Real.log (3 * finrankExpDef_2 F) := by
    have := h_step_hyp_26092
    rw [witt_subspace_eq_lem_1854 hu core_arithmetic_eq_lem_15176, log_exp_eq_lem_2 (by positivity)] at this
    linarith
  have h_exp_hyp_158 : Real.exp (logNorm v) ≤ 3 * finrankExpDef_2 F := by
    rw [← Real.exp_log (by positivity : (0 : ℝ) < 3 * finrankExpDef_2 F)]
    exact Real.exp_le_exp.mpr h_log_le_hyp_782
  have h_exp_hyp_140 : 3 * finrankExpDef_2 F * Real.exp (logNorm v) ≤ 9 * finrankExpDef_2 F ^ 2 := by nlinarith
  have diff_on_diff_exists_lem_8 : Real.log (3 * finrankExpDef_2 F) ≤ Real.log (9 * finrankExpDef_2 F) :=
    Real.log_le_log (by positivity) (by linarith)
  refine ⟨u * v, V, v * V, by ring, mul_ne_zero core_arithmetic_eq_lem_15176 hV, h_step_hyp_39754, ?_, ?_, ?_, ?_, ?_⟩
  ·
    rw [log_exp_eq_lem_2 hμ0] at h_log_hyp_72
    have := Real.log_nonneg (by linarith : (1 : ℝ) ≤ finrankExpDef_2 F)
    linarith
  ·
    have h := log_exp_le_lem_52 (by nlinarith) h_le_hyp_5316
    rw [log_exp_eq_lem_2 (by positivity)] at h
    linarith [finrank_le_lem_330 u]
  ·
    set m := max 1 (house (u : F)) with hm
    have hm1 : 1 ≤ m := le_max_left _ _
    have h_step_hyp_13384 : ∀ w : InfinitePlace F, w (V : F) ≤ 9 * finrankExpDef_2 F * m := by
      intro w
      have h_eq_hyp_8038 := (hU w).1
      have h_eq_hyp_8578 := (hM w).2
      have hwu : w (u : F) ≤ m := (inf_place_le_lem_24 w _).trans (le_max_right _ _)
      have hwv : 0 ≤ w (v : F) := AbsoluteValue.nonneg _ _
      have hwV : 0 ≤ w (V : F) := AbsoluteValue.nonneg _ _
      push_cast at h_eq_hyp_8038 h_eq_hyp_8578
      rw [map_mul] at h_eq_hyp_8038 h_eq_hyp_8578
      have h1 : finrankExpDef_2 F ≤ m * w (v : F) := by nlinarith [mul_le_mul_of_nonneg_right hwu hwv]
      have h2 : finrankExpDef_2 F * w (V : F) ≤ finrankExpDef_2 F * (9 * finrankExpDef_2 F * m) := by
        nlinarith [mul_le_mul_of_nonneg_right h1 hwV]
      exact le_of_mul_le_mul_left h2 hμ0
    have h := log_exp_le_lem_52 (by nlinarith) (witt_subspace_le_of_inf_place_lem_12 h_step_hyp_13384)
    rw [Real.log_mul (by positivity) (by positivity)] at h
    exact h.trans_eq (add_comm _ _)
  · exact log_exp_le_lem_52 (by nlinarith) (h_step_hyp_33772.trans h_exp_hyp_140)
  · exact h_step_hyp_33158.trans (Real.log_le_log (by positivity) h_exp_hyp_140)

end Arithmetic2.AllDegreesForm.WittSubspaceNs908.WittSubspaceNs10
