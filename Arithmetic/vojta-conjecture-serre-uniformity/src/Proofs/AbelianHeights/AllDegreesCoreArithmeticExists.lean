import Proofs.PolynomialRings.AllDegreesIdealNormIdeal
import Proofs.AbelianHeights.IntegralPointsMatrixLinearExists
import Proofs.AbelianHeights.AllDegreesFormFinrankLe206
import Proofs.WittSubspace.AllDegreesFormFinrankLe222
import Proofs.WittSubspace.AllDegreesFormWittSubspaceNe

noncomputable section
namespace Arithmetic2.IntegralPoints.AllDegrees
open NumberField Module IsDedekindDomain IntegralPoints.CoreArithmeticNs2822
open scoped nonZeroDivisors
open AllDegreesForm (finrankLogDef_14 finrankExpDef_4 core_arithmetic_eq_lem_23668 witt_subspace_ne_zero_lem_8 finrank_le_lem_222 finrank_exp_le_lem_12
  finrank_le_lem_206)
variable {F : Type} [Field F] [NumberField F]

theorem core_arithmetic_exists_lem_1188 {I : Ideal (𝓞 F)} (hI : I ≠ ⊥) (r : InfinitePlace F → ℝ)
    (h : (Ideal.absNorm I : ℝ) ≤ Real.exp (∑ w : InfinitePlace F, (w.mult : ℝ) * r w)) :
    ∃ u ∈ I, u ≠ 0 ∧ ∀ w : InfinitePlace F,
      2 * Real.exp (r w) ≤ w (u : F) ∧ w (u : F) ≤ Real.exp (2 * finrankLogDef_14 F + r w) := by
  obtain ⟨u, hu, hb⟩ := core_arithmetic_eq_lem_23668 F (I : FractionalIdeal (𝓞 F)⁰ F) (fun w => Real.exp (r w))
    (by rw [Ne, FractionalIdeal.coeIdeal_eq_zero]; exact hI) (fun _ => Real.exp_pos _) (by
      rw [FractionalIdeal.coeIdeal_absNorm]
      simp only [← Real.exp_nat_mul]
      rw [← Real.exp_sum]
      push_cast
      exact h)
  obtain ⟨u, hm, rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hu
  have lo : ∀ w : InfinitePlace F, 2 * Real.exp (r w) ≤ w (u : F) := fun w =>
    (mul_le_mul_of_nonneg_right finrank_le_lem_222 (Real.exp_pos _).le).trans (hb w).1
  refine ⟨u, hm, fun h0 => ?_, fun w => ⟨lo w, (hb w).2.trans ?_⟩⟩
  · have := lo (Classical.arbitrary _)
    rw [h0, RingOfIntegers.coe_eq_algebraMap, map_zero, map_zero] at this
    linarith [Real.exp_pos (r (Classical.arbitrary _))]
  · rw [Real.exp_add]
    exact mul_le_mul_of_nonneg_right finrank_exp_le_lem_12 (Real.exp_pos _).le

theorem inf_place_log_le_of_prime_spectrum_val_lem {S : Finset (HeightOneSpectrum (𝓞 F))} {t : F} {m : ℕ} (matrix_linear_exists_lem_1318 : t ≠ 0)
    (hm : 1 ≤ m) (hS : ∀ v ∉ S, v.valuation F t ≤ 1) :
    ∃ x u : 𝓞 F, u ≠ 0 ∧ (x : F) = t * (u : F) ^ m ∧ ∀ w : InfinitePlace F,
      2 * Real.exp (AbcStatement.ht t + m * idealNormIdealFinrankDef S - Real.log (max 1 (w t))) ≤ w ((u : F) ^ m) ∧
      w ((u : F) ^ m) ≤ Real.exp (AbcStatement.ht t + m * idealNormIdealFinrankDef S + m * (2 * finrankLogDef_14 F) - Real.log (max 1 (w t))) := by
  have core_arithmetic_exists_lem_828 : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F).ne'
  have hm0 : (m : ℝ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  unfold idealNormIdealFinrankDef
  obtain ⟨σ, h_step_hyp_62168⟩ : ∃ σ, ∑ v ∈ S, Real.log (Ideal.absNorm v.asIdeal : ℝ) = σ := ⟨_, rfl⟩
  have hfin := inf_place_ideal_norm_le_of_prime_spectrum_lem S matrix_linear_exists_lem_1318
  obtain ⟨Λ, hΛ⟩ : ∃ Λ, ∑ w : InfinitePlace F, (w.mult : ℝ) * Real.log (max 1 (w t)) = Λ := ⟨_, rfl⟩
  rw [hΛ] at hfin
  have h_step_hyp_38658 : ∀ v : HeightOneSpectrum (𝓞 F), Ideal.absNorm v.asIdeal ≠ 0 := fun v h0 =>
    v.ne_bot (Ideal.absNorm_eq_zero_iff.1 h0)
  obtain ⟨b, h_step_hyp_54758⟩ : ∃ b : Ideal (𝓞 F), ∏ v ∈ S, v.asIdeal ^ ((IsMatrixLinearExistsPred462 v t + m - 1) / m) = b := ⟨_, rfl⟩
  have artin_galois_exists_lem_376 := ideal_norm_ideal_le_of_prime_spectrum_lem_58 S t m
  rw [h_step_hyp_54758] at artin_galois_exists_lem_376
  have h_ideal_norm_ideal_ne_zero_hyp : Ideal.absNorm b ≠ 0 := by
    rw [← h_step_hyp_54758, map_prod]
    exact Finset.prod_ne_zero_iff.2 fun v _ => by rw [map_pow]; exact pow_ne_zero _ (h_step_hyp_38658 v)
  have hb : b ≠ ⊥ := fun h0 => h_ideal_norm_ideal_ne_zero_hyp (Ideal.absNorm_eq_zero_iff.2 h0)
  have hQ : ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) = Real.exp σ := by
    rw [← h_step_hyp_62168, Real.exp_sum, Nat.cast_prod]
    exact Finset.prod_congr rfl fun v _ =>
      (Real.exp_log (by exact_mod_cast Nat.pos_of_ne_zero (h_step_hyp_38658 v))).symm
  have h_ideal_norm_ideal_le_hyp_16 : (Ideal.absNorm b : ℝ) ^ m ≤ Real.exp ((finrank ℚ F : ℝ) * AbcStatement.ht t - Λ + m * σ) := by
    have h1 : ((Ideal.absNorm b ^ m : ℕ) : ℝ) ≤
        ((∏ v ∈ S, Ideal.absNorm v.asIdeal ^ IsMatrixLinearExistsPred462 v t : ℕ) : ℝ) *
          ((∏ v ∈ S, Ideal.absNorm v.asIdeal : ℕ) : ℝ) ^ m := by
      exact_mod_cast artin_galois_exists_lem_376
    rw [Nat.cast_pow, hQ, ← Real.exp_nat_mul] at h1
    calc (Ideal.absNorm b : ℝ) ^ m ≤ _ := h1
      _ ≤ Real.exp ((finrank ℚ F : ℝ) * AbcStatement.ht t - Λ) * Real.exp (m * σ) := by gcongr
      _ = _ := by rw [← Real.exp_add]
  have h_le_hyp_10760 : (Ideal.absNorm b : ℝ) ≤ Real.exp (((finrank ℚ F : ℝ) * AbcStatement.ht t - Λ) / m + σ) := by
    have e1 : Real.exp (((finrank ℚ F : ℝ) * AbcStatement.ht t - Λ) / m + σ) ^ m =
        Real.exp ((finrank ℚ F : ℝ) * AbcStatement.ht t - Λ + m * σ) := by
      rw [← Real.exp_nat_mul, mul_add, mul_div_cancel₀ _ hm0]
    refine (pow_le_pow_iff_left₀ (Nat.cast_nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 ?_
    rw [e1]; exact h_ideal_norm_ideal_le_hyp_16
  rw [h_step_hyp_62168]
  obtain ⟨u, combinatoricsGraphDef_132, hu0, huw⟩ := core_arithmetic_exists_lem_1188 hb
    (fun w => (AbcStatement.ht t + m * (σ / finrank ℚ F) - Real.log (max 1 (w t))) / m) (h_le_hyp_10760.trans_eq (by
      congr 1
      simp only [← mul_div_assoc, mul_sub]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, hΛ, ← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq]
      field_simp
      ring))
  rw [← h_step_hyp_54758] at combinatoricsGraphDef_132
  obtain ⟨x, hx⟩ := abelian_heights_eq_of_prime_spectrum_ideal_lem_4 hm hS combinatoricsGraphDef_132
  refine ⟨x, u, hu0, hx, fun w => ⟨?_, ?_⟩⟩
  · rw [map_pow]
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) (huw w).1 m)
    rw [mul_pow, ← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]
    exact mul_le_mul_of_nonneg_right (le_self_pow₀ one_le_two (by omega)) (Real.exp_pos _).le
  · rw [map_pow]
    refine (pow_le_pow_left₀ (w.1.nonneg _) (huw w).2 m).trans_eq ?_
    rw [← Real.exp_nat_mul, mul_add, mul_div_cancel₀ _ hm0]
    congr 1
    ring

theorem finrank_lt_lem_80 : CoreArithmeticNs2822 := by
  intro m F _ _ S t Y hm polynomial_rings_eq_lem_2624 hS hY
  have core_arithmetic_exists_lem_828 : (0 : ℝ) < finrank ℚ F := by exact_mod_cast (Module.finrank_pos : 0 < finrank ℚ F)
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (m : ℝ) ≠ 0 := by linarith
  have h_le_hyp_9150 : ∀ w : InfinitePlace F, 1 / 2 ≤ w t := fun w => by
    have := polynomial_rings_eq_lem_2624 w.embedding; rwa [w.norm_embedding_eq] at this
  have matrix_linear_exists_lem_1318 : t ≠ 0 := fun h0 => by
    have := h_le_hyp_9150 (Classical.arbitrary _)
    rw [h0, map_zero] at this; norm_num at this
  have hσ : 0 ≤ idealNormIdealFinrankDef S := div_nonneg (Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _) core_arithmetic_exists_lem_828.le
  have hfe := finrank_le_lem_206 (F := F)
  have hh : 0 ≤ AbcStatement.ht t := div_nonneg (Height.zero_le_logHeight₁ t) (Nat.cast_nonneg _)
  obtain ⟨x, u, hu0, hx, hw⟩ := inf_place_log_le_of_prime_spectrum_val_lem matrix_linear_exists_lem_1318 hm hS
  have h_witt_hyp_30 : Y ≤ m * Y := le_mul_of_one_le_left (by linarith) hm1
  have h_eq_hyp_9184 : 0 ≤ m * idealNormIdealFinrankDef S := by positivity
  have mvpoly_poly_ideal_exists_lem_42 : m * idealNormIdealFinrankDef S + m * (2 * finrankLogDef_14 F) ≤ 2 * (m * Y) := by
    have := mul_le_mul_of_nonneg_left hY (by linarith : (0 : ℝ) ≤ m)
    linarith
  have h_step_hyp_53236 : ∀ w : InfinitePlace F,
      w ((u : F) ^ m) ≤ Real.exp (AbcStatement.ht t + 2 * (m * Y) - Real.log (max 1 (w t))) :=
    fun w => (hw w).2.trans (Real.exp_le_exp.2 (by linarith))
  obtain ⟨hnorm, h_step_hyp_51396⟩ := norm_le_lem_912 h_le_hyp_9150 matrix_linear_exists_lem_1318 hu0 hx h_step_hyp_53236
  have hx1 : ∀ w : InfinitePlace F, 1 ≤ w (x : F) := fun w => by
    have a : Real.exp (Real.log (max 1 (w t))) ≤ 2 * w t := by
      rw [Real.exp_log (by positivity)]; exact max_le (by linarith [h_le_hyp_9150 w]) (by linarith [h_le_hyp_9150 w])
    have b := mul_le_mul a (hw w).1 (by positivity) (by linarith [h_le_hyp_9150 w])
    rw [mul_left_comm, ← Real.exp_add, add_sub_cancel] at b
    rw [hx, map_mul]
    linarith [Real.one_le_exp (add_nonneg hh h_eq_hyp_9184)]
  have hx0 : x ≠ 0 := fun h0 => by
    have := hx1 (Classical.arbitrary _)
    rw [h0, RingOfIntegers.coe_eq_algebraMap, map_zero, map_zero] at this
    linarith
  have artin_galois_ne_zero_lem_828 : 10 * (m : ℝ) * Y = 10 * (m * Y) := mul_assoc _ _ _
  rw [artin_galois_ne_zero_lem_828]
  clear hw mvpoly_poly_ideal_exists_lem_42 h_eq_hyp_9184
  generalize (m : ℝ) * Y = Z at h_witt_hyp_30 h_step_hyp_53236 hnorm ⊢
  generalize AbcStatement.ht t = h at hh h_step_hyp_53236 hnorm h_step_hyp_51396 ⊢
  have hwx : ∀ w : InfinitePlace F, w (x : F) ≤ Real.exp (h + 2 * Z) := fun w => by
    have a : w t ≤ Real.exp (Real.log (max 1 (w t))) := by
      rw [Real.exp_log (by positivity)]; exact le_max_right _ _
    have b := mul_le_mul a (h_step_hyp_53236 w) (w.1.nonneg _) (Real.exp_pos _).le
    rwa [← Real.exp_add, add_sub_cancel, ← map_mul, ← hx] at b
  have hwu : ∀ w : InfinitePlace F, w (u : F) ≤ Real.exp ((h + 2 * Z) / m) := fun w => by
    refine (pow_le_pow_iff_left₀ (w.1.nonneg _) (Real.exp_pos _).le (by omega : m ≠ 0)).1 ?_
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm0]
    refine le_trans (map_pow w _ _).ge ((h_step_hyp_53236 w).trans (Real.exp_le_exp.2 ?_))
    linarith [Real.log_nonneg (le_max_left 1 (w t))]
  have hI : Ideal.span {x, u ^ m} ≠ ⊥ := fun h0 => hx0 (Ideal.span_eq_bot.1 h0 x (by simp))
  obtain ⟨m0, hmem, h_le_hyp_4620, hmw⟩ := core_arithmetic_exists_lem_1188 hI (fun _ => 2 * Z) (by
    rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq, ← Real.log_le_iff_le_exp
      (by exact_mod_cast Nat.pos_of_ne_zero fun h0 => hI (Ideal.absNorm_eq_zero_iff.1 h0))]
    exact hnorm.trans_eq (by ring))
  obtain ⟨c₁, c₂, hc⟩ := Ideal.mem_span_pair.1 hmem
  obtain ⟨c, h_step_hyp_22396⟩ := witt_subspace_ne_zero_lem_8 F (c₂ * u ^ (m - 1)) x hx0
  have h_step_hyp_22856 : m0 = (c₁ + c * u) * x + (c₂ * u ^ (m - 1) - c * x) * u := by
    rw [← hc, ← pow_sub_one_mul (by omega : m ≠ 0) u]; ring
  generalize c₁ + c * u = u1 at h_step_hyp_22856
  generalize c₂ * u ^ (m - 1) - c * x = core_arithmetic_eq_lem_20322 at h_step_hyp_22856 h_step_hyp_22396
  have hρ : finrankExpDef_4 F ≤ Real.exp (2 * Z) := by
    linarith [finrank_exp_le_lem_12 (F := F), finrank_le_lem_222 (F := F),
      Real.exp_le_exp.2 (show 2 * finrankLogDef_14 F ≤ 2 * Z by linarith)]
  have log_height_le_lem_26 : (h + 2 * Z) / m ≤ h + 2 * Z := div_le_self (by linarith) hm1
  have h_step_hyp_4244 : ∀ w : InfinitePlace F, w (m0 : F) ≤ Real.exp (4 * Z) :=
    fun w => (hmw w).2.trans (Real.exp_le_exp.2 (by linarith))
  refine ⟨x, u, u1, core_arithmetic_eq_lem_20322, m0, hx, hx0, hu0, h_le_hyp_4620, h_step_hyp_22856, (Arithmetic2.F.witt_subspace_le_of_inf_place_exp_lem_2 x _ (by linarith) hwx).trans (by linarith), ?_,
    Arithmetic2.F.witt_subspace_le_of_inf_place_exp_lem_2 u1 _ (by linarith) fun w => ?_, Arithmetic2.F.witt_subspace_le_of_inf_place_exp_lem_2 core_arithmetic_eq_lem_20322 _ (by linarith) fun w => ?_,
    (Arithmetic2.F.witt_subspace_le_of_inf_place_exp_lem_2 m0 _ (by linarith) h_step_hyp_4244).trans (by linarith), ?_⟩
  · have := mul_le_mul_of_nonneg_left (Arithmetic2.F.witt_subspace_le_of_inf_place_exp_lem_2 u _ (div_nonneg (by linarith) (by linarith)) hwu)
      (by linarith : (0 : ℝ) ≤ m)
    rw [mul_div_cancel₀ _ hm0] at this
    linarith
  · have a : (u1 : F) * x = m0 - core_arithmetic_eq_lem_20322 * u := by rw [h_step_hyp_22856]; push_cast; ring
    have b : w (u1 : F) * w (x : F) ≤ w (m0 : F)    + w (core_arithmetic_eq_lem_20322 : F) * w (u : F) := by
      rw [← map_mul w, ← map_mul w, a]
      exact w.1.sub_le_add _ _
    have c : w (core_arithmetic_eq_lem_20322 : F) * w (u : F) ≤ Real.exp (2 * Z) * w (x : F) * Real.exp (h + 2 * Z) :=
      mul_le_mul ((h_step_hyp_22396 w).trans (mul_le_mul_of_nonneg_right hρ (w.1.nonneg _)))
        ((hwu w).trans (Real.exp_le_exp.2 log_height_le_lem_26)) (w.1.nonneg _) (by positivity)
    rw [mul_right_comm, ← Real.exp_add] at c
    have d : w (m0 : F) ≤ Real.exp (2 * Z + (h      + 2 * Z)) * w (x : F) :=
      ((h_step_hyp_4244 w).trans (Real.exp_le_exp.2 (by linarith))).trans (le_mul_of_one_le_right (Real.exp_pos _).le (hx1 w))
    have e : w (u1 : F) ≤ 2 * Real.exp (2 * Z +     (h + 2 * Z)) :=
      le_of_mul_le_mul_right (by linarith) (lt_of_lt_of_le one_pos (hx1 w))
    refine e.trans ?_
    rw [show h + 10 * Z = 6 * Z + (2 * Z + (h +     2 * Z)) by ring, Real.exp_add (6 * Z)]
    exact mul_le_mul_of_nonneg_right (by linarith   [Real.add_one_le_exp (6 * Z)]) (Real.exp_pos _).le
  · refine (h_step_hyp_22396 w).trans ((mul_le_mul hρ (hwx w) (w.1.nonneg _) (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add]
    exact Real.exp_le_exp.2 (by linarith)
  · rw [AllDegreesForm.logNorm, le_div_iff₀ core_arithmetic_exists_lem_828]
    refine le_trans (by linarith) (h_step_hyp_51396.trans (Real.log_le_log ?_ (le_max_right _ _)))
    exact abs_pos.2 (Int.cast_ne_zero.2 (Algebra.norm_ne_zero_iff.2 hx0))

end Arithmetic2.IntegralPoints.AllDegrees
