module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois1584

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs2074

private theorem artin_galois_le_lem_3256 (E : SchemesCurvesNs564 L) : (7 : ℝ) ≤ E.sc.Y := by
  have coeff_ne_zero_of_val_lem : E.sc.ω.S.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h1 := E.sc.ω.artin_galois_eq_of_sum_lem_26
    rw [h, Finset.sum_empty] at h1
    exact zero_ne_one h1
  obtain ⟨P, hP⟩ := coeff_ne_zero_of_val_lem
  obtain ⟨-, h2⟩ := E.sc.computable_exists_lem_38 P hP
  have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast E.sc.ω.prop_fld_2172 P hP
  exact h7.trans h2

private theorem log_card_le_lem_260 (E : SchemesCurvesNs564 L) (hE : E.ConvexMeasureSitesNs2 7) :
    (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) ≤ E.sc.T := by
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.prop_fld_1142
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt.le
  have hP0 : (0 : ℝ) < (E.P : ℝ) := lt_of_lt_of_le one_pos hP1
  have htop : ((E.top : ℕ) : ℝ) = (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by simp [SchemesCurvesNs564.top]
  rw [htop, Real.log_pow]
  have h_log_le_hyp_12 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hP0 _) E.pow_le
  have h_log_card_le_hyp_24 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos h_diff_hyp).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h_lt_hyp_1888 : E.Z ≤ E.Z ^ 6 := by
    calc E.Z = E.Z ^ 1 := (pow_one _).symm
      _ ≤ E.Z ^ 6 := pow_le_pow_right₀ val_fld_588 (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by
        apply mul_le_mul hceil (h_log_le_hyp_12.trans h_log_card_le_hyp_24) _ (by positivity)
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1)
    _ ≤ E.Z ^ 7 := by
        nlinarith [mul_nonneg (sub_nonneg.2 h_lt_hyp_1888) (by linarith : (0 : ℝ) ≤ E.Z - 1),
          mul_nonneg h_diff_hyp.le (by linarith [E.prop_fld_1142] : (0 : ℝ) ≤ E.Z - 2)]
    _ ≤ E.sc.T := hE.2.1

private theorem sqrt_le_lem_100 (E : SchemesCurvesNs564 L) : (E.υ : ℝ) ≤ 1 + 2 * Real.sqrt E.Z := by
  have hP1 : (1 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have h_le_hyp_7330 : 1 ≤ Real.log (E.P : ℝ) := by
    rw [Real.le_log_iff_exp_le hP0]
    have h5 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.core_arithmetic_le_lem_6742
    have := Real.exp_one_lt_d9
    linarith
  have hpos : (0 : ℝ) < (E.P : ℝ) ^ E.υ := pow_pos hP0 _
  have hle : (E.P : ℝ) ^ E.υ ≤ (E.P : ℝ) * E.sc.lo ^ 2 := E.prop_fld_170
  have h_exp_hyp_66 : E.sc.lo ^ 2 ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hle
    linarith
  have diff_on_diff_exists_lem_8 := Real.log_le_log hpos hle
  rw [Real.log_pow, Real.log_mul hP0.ne' h_exp_hyp_66, Real.log_pow] at diff_on_diff_exists_lem_8
  have hs : 0 ≤ Real.sqrt E.Z := Real.sqrt_nonneg _
  have h1 : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ (1 + 2 * Real.sqrt E.Z) * Real.log (E.P : ℝ) := by
    have := E.log_sqrt_le_fld_2
    push_cast at diff_on_diff_exists_lem_8
    nlinarith
  exact le_of_mul_le_mul_right h1 (by linarith)


theorem coreArithmeticDef_60 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ m r : ℕ, (m : ℝ) ≤ E.Z → (r : ℝ) ≤ E.Z ^ 3 →
    E.SchemesCurvesNs40 m r (artinGaloisDef_1584 E 2) ∧ E.SchemesCurvesNs40 m r (artinGaloisDef_1584 E 3) ∧ E.SchemesCurvesNs40 m r E.top ∧
      E.P ^ r ∣ artinGaloisDef_1584 E 2 ∧ E.P ^ r ∣ artinGaloisDef_1584 E 3 ∧ E.P ^ r ∣ E.top ∧
      artinGaloisDef_1584 E 3 * E.Υ ≤ artinGaloisDef_1584 E 2 ∧ artinGaloisDef_1584 E 2 * E.Υ ≤ E.top ∧ artinGaloisDef_1584 E 2 ≤ E.top ∧
      artinGaloisDef_1584 E 3 ≤ E.top ∧ r ≤ ⌈E.Z ^ 5⌉₊ := by
  refine ⟨7, fun E hE m r hm hr => ?_⟩
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_le_hyp_9648 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have hP1 : (1 : ℝ) < (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have h_mem_hyp_3346 : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have h_le_hyp_7330 : 1 ≤ Real.log (E.P : ℝ) := by
    rw [Real.le_log_iff_exp_le hP0]
    have h5 : (5 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.core_arithmetic_le_lem_6742
    have := Real.exp_one_lt_d9
    linarith
  set N := ⌈E.Z ^ 5⌉₊ with hN
  have h_step_hyp_28710 : E.Z ^ 5 ≤ (N : ℝ) := Nat.le_ceil _
  have hs0 : 0 ≤ Real.sqrt E.Z := Real.sqrt_nonneg _
  have hss : Real.sqrt E.Z * Real.sqrt E.Z = E.Z := Real.mul_self_sqrt (by linarith)
  have hs1 : 1 ≤ Real.sqrt E.Z := by nlinarith
  have h_ne_zero_hyp_1822 : Real.sqrt E.Z ≤ E.Z := by nlinarith
  have h_mem_hyp_920 := sqrt_le_lem_100 E
  have hZ2 : (15 : ℝ) ≤ E.Z ^ 2 := by nlinarith
  have h_le_hyp_14548 : E.Z ^ 3 = E.Z * E.Z ^ 2 := by ring
  have h_le_hyp_11548 : E.Z ^ 5 = E.Z ^ 3 * E.Z ^ 2 := by ring
  have h_le_hyp_2740 : 15 * E.Z ≤ E.Z ^ 3 := by nlinarith
  have h_le_hyp_5378 : E.Z ^ 2 ≤ E.Z ^ 3 := by nlinarith
  have h_le_hyp_1372 : E.Z ^ 3 * 15 ≤ E.Z ^ 5 := by rw [h_le_hyp_11548]; exact mul_le_mul_of_nonneg_left hZ2 (by positivity)
  have h_eq_hyp_4454 : E.Z ^ 2 + 10 * E.Z + 5 ≤ E.Z ^ 5 := by nlinarith
  have h_le_hyp_6444 : 2 * E.Z ^ 3 ≤ E.Z ^ 5 := by nlinarith
  have h_integrable_hyp_122 : (r : ℝ) + 5 * (E.υ : ℝ) + 5 ≤ (N : ℝ) := by nlinarith
  have matrix_linear_eq_lem_5150 : r + 5 * E.υ + 5 ≤ N := by exact_mod_cast h_integrable_hyp_122
  have h_le_hyp_814 : ((E.Υ : ℕ) : ℝ) = (E.P : ℝ) ^ E.υ := by simp [SchemesCurvesNs564.Υ]
  have artin_galois_eq_lem_3870 : ∀ j, ((ArtinGaloisNs2074.artinGaloisDef_1584 E j : ℕ) : ℝ) = (E.P : ℝ) ^ (N - j * E.υ) := fun j => by
    simp [ArtinGaloisNs2074.artinGaloisDef_1584, hN]
  have htop : E.top = E.P ^ N := rfl
  have h_step_hyp_11512 := artin_galois_le_lem_3256 E
  have h_step_hyp_51112 : Real.log E.sc.Y ≤ Real.sqrt E.Z := E.log_sqrt_le_fld
  have h_log_le_hyp_598 : E.sc.Y ^ m * ((E.Υ : ℕ) : ℝ) ^ 2 ≤ (E.P : ℝ) ^ (N - 3 * E.υ) := by
    rw [h_le_hyp_814, ← Real.log_le_log_iff (mul_pos (pow_pos (by linarith) _) (pow_pos (pow_pos hP0 _) _)) (pow_pos hP0 _),
      Real.log_mul (pow_pos (by linarith) _).ne' (pow_pos (pow_pos hP0 _) _).ne']
    simp only [Real.log_pow]
    rw [Nat.cast_sub (by omega)]
    push_cast
    have h_eq_hyp_1020 : 0 ≤ Real.log E.sc.Y := Real.log_nonneg (by linarith)
    have h_witt_hyp_30 : (m : ℝ) * Real.log E.sc.Y ≤ E.Z * Real.sqrt E.Z :=
      mul_le_mul hm h_step_hyp_51112 h_eq_hyp_1020 (by linarith)
    have h_log_sqrt_le_hyp : (E.υ : ℝ) * Real.log (E.P : ℝ) ≤ (1 + 2 * Real.sqrt E.Z) * Real.log (E.P : ℝ) :=
      mul_le_mul_of_nonneg_right h_mem_hyp_920 (by linarith)
    have h_eq_hyp_322 : E.Z * Real.sqrt E.Z + 5 + 10 * Real.sqrt E.Z ≤ (N : ℝ) := by nlinarith
    have core_arithmetic_eq_lem_1694 : (E.Z * Real.sqrt E.Z + 5 + 10 * Real.sqrt E.Z) * Real.log (E.P : ℝ) ≤ N * Real.log (E.P : ℝ) :=
      mul_le_mul_of_nonneg_right h_eq_hyp_322 (by linarith)
    have prop_fld_1940 : E.Z * Real.sqrt E.Z ≤ E.Z * Real.sqrt E.Z * Real.log (E.P : ℝ) :=
      le_mul_of_one_le_right (by positivity) h_le_hyp_7330
    nlinarith
  have h_le_hyp_9144 : ∀ j, 2 ≤ j → j ≤ 3 → E.SchemesCurvesNs40 m r (ArtinGaloisNs2074.artinGaloisDef_1584 E j) := fun j hj2 h_step_hyp_19028 => by
    have h_le_hyp_10456 : j * E.υ ≤ 3 * E.υ := Nat.mul_le_mul_right _ h_step_hyp_19028
    have h_le_hyp_10550 : 2 * E.υ ≤ j * E.υ := Nat.mul_le_mul_right _ hj2
    refine ⟨?_, ?_, Or.inl ?_⟩
    · rw [artin_galois_eq_lem_3870 j]
      refine h_log_le_hyp_598.trans (pow_le_pow_right₀ hP1.le (by omega))
    · change E.P ^ r * (E.P ^ E.υ) ^ 2 ≤ E.P ^ (N - j * E.υ)
      rw [← pow_mul, ← pow_add]
      exact Nat.pow_le_pow_right h_mem_hyp_3346 (by omega)
    · change E.P ^ (N - j * E.υ) * E.P ^ E.υ ≤ E.P ^ N
      rw [← pow_add]
      exact Nat.pow_le_pow_right h_mem_hyp_3346 (by omega)
  have h_le_hyp_12092 : ArtinGaloisNs2074.artinGaloisDef_1584 E 3 ≤ E.top := Nat.pow_le_pow_right h_mem_hyp_3346 (by omega)
  have h_val_le_hyp_16 : ArtinGaloisNs2074.artinGaloisDef_1584 E 2 ≤ E.top := Nat.pow_le_pow_right h_mem_hyp_3346 (by omega)
  have val_fld_3972 : E.SchemesCurvesNs40 m r (ArtinGaloisNs2074.artinGaloisDef_1584 E 3) := h_le_hyp_9144 3 (by norm_num) le_rfl
  have hS2 : E.SchemesCurvesNs40 m r (ArtinGaloisNs2074.artinGaloisDef_1584 E 2) := h_le_hyp_9144 2 le_rfl (by norm_num)
  have hST : E.SchemesCurvesNs40 m r E.top := by
    refine ⟨?_, ?_, Or.inr rfl⟩
    · exact val_fld_3972.1.trans (by exact_mod_cast h_le_hyp_12092)
    · exact val_fld_3972.2.1.trans h_le_hyp_12092
  refine ⟨hS2, val_fld_3972, hST, pow_dvd_pow _ (by omega), pow_dvd_pow _ (by omega), pow_dvd_pow _ (by omega), ?_, ?_, h_val_le_hyp_16,
    h_le_hyp_12092, by omega⟩
  · change E.P ^ (N - 3 * E.υ) * E.P ^ E.υ ≤ E.P ^ (N - 2 * E.υ)
    rw [← pow_add]
    exact Nat.pow_le_pow_right h_mem_hyp_3346 (by omega)
  · change E.P ^ (N - 2 * E.υ) * E.P ^ E.υ ≤ E.P ^ N
    rw [← pow_add]
    exact Nat.pow_le_pow_right h_mem_hyp_3346 (by omega)

theorem artin_galois_le_lem_528 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ (m r q q' : ℕ) (a : ConvexMeasureNs884 L), E.ArtinGaloisNs1154 m a q →
    E.SchemesCurvesNs40 m r q' → q' ≤ E.top → E.ArtinGaloisNs1154 m a q' := by
  refine ⟨7, fun E hE m r q q' a h_step_hyp_23190 h_step_hyp_59220 hle => ?_⟩
  obtain ⟨h1, h2, h3, h4, -, -⟩ := h_step_hyp_23190
  have h_step_hyp_11512 := artin_galois_le_lem_3256 E
  have h_eq_hyp_4008 : ((E.Υ : ℕ) : ℝ) = (E.P : ℝ) ^ E.υ := by simp [SchemesCurvesNs564.Υ]
  have h_le_hyp_11730 : (1 : ℝ) ≤ ((E.Υ : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  have hlo : E.sc.lo ≤ ((E.Υ : ℕ) : ℝ) ^ 2 := by
    rcases le_total E.sc.lo 1 with hl | hl
    · nlinarith
    · have hsq : E.sc.lo ^ 2 ≤ (E.P : ℝ) ^ E.υ := E.prop_fld_1228
      rw [← h_eq_hyp_4008] at hsq
      nlinarith
  have h_le_hyp_4050 : (1 : ℝ) ≤ E.sc.Y ^ m := one_le_pow₀ (by linarith)
  have hq' : (0 : ℝ) < q' := by
    have := h_step_hyp_59220.1
    nlinarith
  refine ⟨h1, h2, h3, h4, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hlo (by linarith)).trans h_step_hyp_59220.1
  · refine (mul_le_mul_of_nonneg_left (Real.log_le_log hq' (show (q' : ℝ) ≤ ((E.top : ℕ) : ℝ) by exact_mod_cast hle)) (Nat.cast_nonneg _)).trans ?_
    exact log_card_le_lem_260 E hE

end ArtinGaloisNs2074

end ArtinDedekindLSeries.SchemesCurvesNs564

end
