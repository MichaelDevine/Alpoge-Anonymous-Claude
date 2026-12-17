import Proofs.NumberField.NumberFieldPlaceMvpoly98

open scoped BigOperators
noncomputable section
namespace aux_sym_5167.Flat.AuxNs21
open MvPolynomial NumberField aux_sym_349 aux_sym_5167.aux_sym_10058 Module IsDedekindDomain

namespace AuxNs6836

variable {F : Type} [Field F] [NumberField F]

variable {x : F} {θ : ℝ} {a b : 𝓞 F} {r : ℕ} {f : aux_sym_371 r} {S : Finset (HeightOneSpectrum (𝓞 F))}
  {m y : HeightOneSpectrum (𝓞 F) → ℕ}

theorem finrank_sum_le_lem_2 (hB : AuxNs311 x θ a b) {g : HeightOneSpectrum (𝓞 F) → ℕ}
    (hg : ∀ v ∈ S, g v ≤ 2 * aux_sym_61 v (a * b * (a + b))) :
    ∑ v ∈ S, (g v : ℝ) * aux_sym_127 v ≤ 2 * (finrank ℚ F * (3 * θ)) := by
  obtain ⟨-, h0⟩ := hB.eq
  have h_step_42243 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ aux_sym_127 v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  have habc := ideal_log_le_lem_10 h0
  have aux_sym_2961 := (aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_8249 F (a * b) (a + b)).1
  have aux_sym_7560 := (aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_8249 F a b).1
  obtain ⟨la, lb, lc, -⟩ := hB.le
  calc ∑ v ∈ S, (g v : ℝ) * aux_sym_127 v ≤ ∑ v ∈ S, 2 * ((aux_sym_61 v (a * b * (a + b)) : ℝ) * aux_sym_127 v) := by
        refine Finset.sum_le_sum fun v aux_sym_6589 => ?_
        have h7 : (g v : ℝ) ≤ 2 * (aux_sym_61 v (a * b * (a + b)) : ℝ) := by exact_mod_cast hg v aux_sym_6589
        nlinarith [h_step_42243 v]
    _ = 2 * ∑ v ∈ S, (aux_sym_61 v (a * b * (a + b)) : ℝ) * aux_sym_127 v := by rw [Finset.mul_sum]
    _ ≤ 2 * (finrank ℚ F * (3 * θ)) := by
        have := ideal_log_le_of_finset_lem_3 h0 S
        nlinarith

theorem aux_lem_9604 (hP : AuxNs770) (hB : AuxNs311 x θ a b)
    (hS : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ aux_sym_61 v (![a, b, a + b] f.aux_sym_288) = aux_sym_61 v (![b, a, a] f.aux_sym_288) + m v ∧
      AuxNs1035 f (m v) (auxDef_8222 v) (y v)) :
    ∃ π : 𝓞 F, π ≠ 0 ∧ aux_sym_2211 π ≤ 7 * θ ∧ (∀ v ∈ S, aux_sym_61 v π = y v) ∧
      ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ numberFieldIdealDef_3 F → π ∈ v.asIdeal ^ j := by
  have hθ := aux_le_lem_103 hB
  obtain ⟨-, h0⟩ := hB.eq
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_38340 := (aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.aux_lem_19497 F).1
  choose ϖ h_step_47700 hϖ using fun v : HeightOneSpectrum (𝓞 F) => aux_lem_6237 v
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hI : numberFieldIdealDef_3 F ≠ ⊥ := mul_ne_zero hD0 fun h => hD0 (le_bot_iff.1 (by
    rw [← Ideal.zero_eq_bot, ← h]
    exact Ideal.le_radical))
  have h_step_42243 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ aux_sym_127 v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  have h_step_15713 : 0 ≤ Real.log (Ideal.absNorm (numberFieldIdealDef_3 F)) := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI))
  obtain ⟨W, hW⟩ : ∃ W, ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * aux_sym_127 v + Real.log (Ideal.absNorm (numberFieldIdealDef_3 F)) = W :=
    ⟨_, rfl⟩
  have h_step_30850 : 0 ≤ W := by
    rw [← hW]
    exact add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (h_step_42243 v)) h_step_15713
  have hν : (finrank ℚ F : ℝ) * (W / finrank ℚ F) = W := by field_simp
  obtain ⟨z, h_step_18726, h_step_3067, h_step_12762, h_step_6136⟩ := hP F S (fun v => ϖ v ^ y v) (fun v => y v + 1) (numberFieldIdealDef_3 F) 1
    (W / finrank ℚ F) hI (by rw [hν, ← hW]; simp [map_one])
  refine ⟨z, h_step_18726, ?_, fun v aux_sym_6589 => ?_, h_step_12762⟩
  ·
    have hcR := (aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.aux_lem_19497 F).2.1
    have h_step_12390 : 0 ≤ W / finrank ℚ F := div_nonneg h_step_30850 hd.le
    have h_step_31160 : ∀ w : InfinitePlace F, w (z : F) ≤ 3 * finrankExpDef F * Real.exp (W / finrank ℚ F) := fun w => by
      simpa [map_one] using h_step_6136 w
    have h1 := le_of_place_lem_124 (by nlinarith [Real.one_le_exp h_step_12390]) h_step_31160
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
      Real.log_exp] at h1
    have hsum : ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * aux_sym_127 v ≤ 2 * (finrank ℚ F * (3 * θ)) := by
      have habc := ideal_log_le_lem_10 h0
      have aux_sym_2961 := (aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_8249 F (a * b) (a + b)).1
      have aux_sym_7560 := (aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_8249 F a b).1
      obtain ⟨la, lb, lc, -⟩ := hB.le
      calc ∑ v ∈ S, ((y v + 1 : ℕ) : ℝ) * aux_sym_127 v ≤ ∑ v ∈ S, 2 * ((aux_sym_61 v (a * b * (a + b)) : ℝ) * aux_sym_127 v) := by
            refine Finset.sum_le_sum fun v aux_sym_6589 => ?_
            obtain ⟨hmem, hm, -, -, h_step_50446, -⟩ := hS v aux_sym_6589
            obtain ⟨-, -, -, -, aux_sym_6822⟩ := aux_ne_zero_lem_784 hB f.aux_sym_288
            have h3 := aux_le_lem_3795 hB v
            have h4 : 1 ≤ aux_sym_61 v (a * b * (a + b)) := (aux_iff_lem_122 v h0 1).1 (by rwa [pow_one])
            have h5 := aux_sym_6822 v
            have aux_sym_10106 : y v + 1 ≤ 2 * aux_sym_61 v (a * b * (a + b)) := by
              rcases le_max_iff.1 h_step_50446 with h | h <;> omega
            have h7 : ((y v + 1 : ℕ) : ℝ) ≤ 2 * (aux_sym_61 v (a * b * (a + b)) : ℝ) := by exact_mod_cast aux_sym_10106
            nlinarith [h_step_42243 v]
        _ = 2 * ∑ v ∈ S, (aux_sym_61 v (a * b * (a + b)) : ℝ) * aux_sym_127 v := by rw [Finset.mul_sum]
        _ ≤ 2 * (finrank ℚ F * (3 * θ)) := by
            have := ideal_log_le_of_finset_lem_3 h0 S
            nlinarith
    have aux_sym_5417 := finrank_ideal_le_lem_11 (F := F)
    have h_step_32225 : W / finrank ℚ F ≤ 6 * θ + 2 * numberFieldFinrankLogDef_102 F := by
      rw [div_le_iff₀ hd, ← hW]
      nlinarith
    have h_step_2515 : Real.log (finrankExpDef F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F := by
      unfold finrankExpDef
      rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
        Real.log_pow]
      push_cast
      ring
    have h_step_40286 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
    have aux_sym_10106 : Real.log 3 + Real.log 2 ≤ 5 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
      linarith
    have aux_sym_6822 := hB.le.2.2.2
    unfold numberFieldFinrankLogDef_47 at aux_sym_6822
    push_cast at aux_sym_6822
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  ·
    have hc : ϖ v ^ y v ≠ 0 := pow_ne_zero _ (h_step_47700 v)
    have ho : aux_sym_61 v (ϖ v ^ y v) = y v := by rw [aux_lem_108 v (h_step_47700 v), hϖ v, mul_one]
    have := aux_lem_32934 v hc (by rw [ho]; exact h_step_3067 v aux_sym_6589)
    rw [this.2, ho]

theorem aux_lem_3381 (hP : AuxNs770) (hB : AuxNs311 x θ a b)
    (hS : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ aux_sym_61 v (![a, b, a + b] f.aux_sym_288) = aux_sym_61 v (![b, a, a] f.aux_sym_288) + m v ∧
      AuxNs1035 f (m v) (auxDef_8222 v) (y v)) (hs : f.shift = true) :
    ∃ A : 𝓞 F, ![a, b, a + b] f.aux_sym_288 - A * ![b, a, a] f.aux_sym_288 ≠ 0 ∧
      aux_sym_2211 (![a, b, a + b] f.aux_sym_288 - A * ![b, a, a] f.aux_sym_288) ≤ 8 * θ ∧ aux_sym_2211 A ≤ 7 * θ ∧
      (∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ numberFieldIdealDef_3 F → A ∈ v.asIdeal ^ j) ∧
      ∀ v ∈ S, (∃ (z : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ auxDef_8222 v ∧ 0 < N ∧
          A - z ^ N ∈ v.asIdeal ^ (auxDef_8222 v + 1)) ∧
        aux_sym_61 v (![b, a, a] f.aux_sym_288) + 1 ≤ aux_sym_61 v (![a, b, a + b] f.aux_sym_288 - A * ![b, a, a] f.aux_sym_288) ∧
        aux_sym_61 v (![a, b, a + b] f.aux_sym_288 - A * ![b, a, a] f.aux_sym_288) ≤ aux_sym_61 v (![b, a, a] f.aux_sym_288) + auxDef_8222 v + 1 := by
  have hθ := aux_le_lem_103 hB
  obtain ⟨-, h0⟩ := hB.eq
  obtain ⟨h_step_17229, h_step_19156, h_step_25862, h_step_25832, -⟩ := aux_ne_zero_lem_784 hB f.aux_sym_288
  rcases S.eq_empty_or_nonempty with hS0 | ⟨v0, aux_sym_10642⟩
  · subst hS0
    refine ⟨0, by rwa [zero_mul, sub_zero], by rw [zero_mul, sub_zero]; linarith, by rw [aux_eq_zero_lem_513]; linarith,
      fun v _ j _ => Submodule.zero_mem _, fun v aux_sym_6589 => by simp at aux_sym_6589⟩
  have hloc : ∀ v ∈ S, aux_sym_61 v (![a, b, a + b] f.aux_sym_288) = aux_sym_61 v (![b, a, a] f.aux_sym_288) := fun v aux_sym_6589 => by
    obtain ⟨-, hm, -, -, -, h_step_45126⟩ := hS v aux_sym_6589
    simp only [hs, if_true] at h_step_45126
    rw [hm, h_step_45126.1, add_zero]
  have hex : ∀ v ∈ S, ∃ c : 𝓞 F, (∃ (z : 𝓞 F) (N : ℕ), (N : 𝓞 F) ∈ v.asIdeal ^ auxDef_8222 v ∧ 0 < N ∧
      c - z ^ N ∈ v.asIdeal ^ (auxDef_8222 v + 1)) ∧ ![a, b, a + b] f.aux_sym_288 - c * ![b, a, a] f.aux_sym_288 ≠ 0 ∧
      aux_sym_61 v (![b, a, a] f.aux_sym_288) + 1 ≤ aux_sym_61 v (![a, b, a + b] f.aux_sym_288 - c * ![b, a, a] f.aux_sym_288) ∧
      aux_sym_61 v (![a, b, a + b] f.aux_sym_288 - c * ![b, a, a] f.aux_sym_288) ≤ aux_sym_61 v (![b, a, a] f.aux_sym_288) + auxDef_8222 v + 1 :=
    fun v aux_sym_6589 => aux_ne_zero_lem_295 v (auxDef_8222 v) h_step_17229 h_step_19156 (hloc v aux_sym_6589)
  choose! c h_step_8024 h_step_4310 hc1 aux_sym_514 using hex
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_38340 := (aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.aux_lem_19497 F).1
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have hI : numberFieldIdealDef_3 F ≠ ⊥ := mul_ne_zero hD0 fun h => hD0 (le_bot_iff.1 (by
    rw [← Ideal.zero_eq_bot, ← h]
    exact Ideal.le_radical))
  have h_step_42243 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ aux_sym_127 v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  have h_step_15713 : 0 ≤ Real.log (Ideal.absNorm (numberFieldIdealDef_3 F)) := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI))
  obtain ⟨W, hW⟩ : ∃ W, ∑ v ∈ S, ((auxDef_8222 v + 2 : ℕ) : ℝ) * aux_sym_127 v +
      Real.log (Ideal.absNorm (numberFieldIdealDef_3 F)) = W := ⟨_, rfl⟩
  have h_step_30850 : 0 ≤ W := by
    rw [← hW]
    exact add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (h_step_42243 v)) h_step_15713
  have hν : (finrank ℚ F : ℝ) * (W / finrank ℚ F) = W := by field_simp
  obtain ⟨A, -, h_step_109, h_step_18802, h_step_17339⟩ := hP F S c (fun v => auxDef_8222 v + 2) (numberFieldIdealDef_3 F) 1
    (W / finrank ℚ F) hI (by rw [hν, ← hW]; simp [map_one])
  have h_step_26621 : ∀ v ∈ S, ![a, b, a + b] f.aux_sym_288 - A * ![b, a, a] f.aux_sym_288 ≠ 0 ∧
      aux_sym_61 v (![a, b, a + b] f.aux_sym_288 - A * ![b, a, a] f.aux_sym_288) =
        aux_sym_61 v (![a, b, a + b] f.aux_sym_288 - c v * ![b, a, a] f.aux_sym_288) := fun v aux_sym_6589 => by
    refine aux_lem_32934 v (h_step_4310 v aux_sym_6589) ?_
    have h1 : -((A - c v) * ![b, a, a] f.aux_sym_288) ∈ v.asIdeal ^ (auxDef_8222 v + 2 + aux_sym_61 v (![b, a, a] f.aux_sym_288)) := by
      rw [Ideal.neg_mem_iff, pow_add]
      exact Ideal.mul_mem_mul (h_step_109 v aux_sym_6589) ((aux_iff_lem_122 v h_step_19156 _).2 le_rfl)
    rw [show ![a, b, a + b] f.aux_sym_288 - A * ![b, a, a] f.aux_sym_288 - (![a, b, a + b] f.aux_sym_288 - c v * ![b, a, a] f.aux_sym_288) =
      -((A - c v) * ![b, a, a] f.aux_sym_288) by ring]
    exact Ideal.pow_le_pow_right (by have := aux_sym_514 v aux_sym_6589; omega) h1
  have hcR := (aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.aux_lem_19497 F).2.1
  have h_step_12390 : 0 ≤ W / finrank ℚ F := div_nonneg h_step_30850 hd.le
  have h_step_31160 : ∀ w : InfinitePlace F, w (A : F) ≤ 3 * finrankExpDef F * Real.exp (W / finrank ℚ F) := fun w => by
    simpa [map_one] using h_step_17339 w
  have h1 := le_of_place_lem_124 (by nlinarith [Real.one_le_exp h_step_12390]) h_step_31160
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_exp] at h1
  have hsum := finrank_sum_le_lem_2 (S := S) hB (g := fun v => auxDef_8222 v + 2) fun v aux_sym_6589 => by
    have h3 := aux_le_lem_3795 hB v
    have h4 : 1 ≤ aux_sym_61 v (a * b * (a + b)) := (aux_iff_lem_122 v h0 1).1 (by rw [pow_one]; exact (hS v aux_sym_6589).1)
    omega
  beta_reduce at hsum
  have aux_sym_5417 := finrank_ideal_le_lem_11 (F := F)
  have h_step_32225 : W / finrank ℚ F ≤ 6 * θ + 2 * numberFieldFinrankLogDef_102 F := by
    rw [div_le_iff₀ hd, ← hW]
    nlinarith
  have h_step_2515 : Real.log (finrankExpDef F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F := by
    unfold finrankExpDef
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
      Real.log_pow]
    push_cast
    ring
  have h_step_40286 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have aux_sym_10106 : Real.log 3 + Real.log 2 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have h2 : Real.log 2 ≤ 1 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have aux_sym_6822 := hB.le.2.2.2
  unfold numberFieldFinrankLogDef_47 at aux_sym_6822
  push_cast at aux_sym_6822
  have h_step_55556 : aux_sym_2211 A ≤ 6 * θ + (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * numberFieldFinrankLogDef_102 F) := by
    linarith
  have h_step_41736 : Real.log 2 + (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * numberFieldFinrankLogDef_102 F) ≤ θ := by
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  have aux_sym_7560 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h_step_27671 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  refine ⟨A, (h_step_26621 v0 aux_sym_10642).1, ?_, by linarith, h_step_18802, fun v aux_sym_6589 => ⟨?_, ?_, ?_⟩⟩
  · have h7 := log_le_lem_213 (![a, b, a + b] f.aux_sym_288) (A * ![b, a, a] f.aux_sym_288)
    have h_step_21241 := (aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_8249 F A (![b, a, a] f.aux_sym_288)).1
    have h_step_256 := max_le_iff.2 (⟨by linarith, by linarith⟩ : aux_sym_2211 (![a, b, a + b] f.aux_sym_288) ≤ 7 * θ +
      (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * numberFieldFinrankLogDef_102 F) ∧
      aux_sym_2211 (A * ![b, a, a] f.aux_sym_288) ≤ 7 * θ +
      (Real.log 3 + Real.log 2 + 2 * Real.log (finrank ℚ F) + 3 * numberFieldFinrankLogDef_102 F))
    linarith
  · obtain ⟨z, N, hN, aux_sym_6804, hz⟩ := h_step_8024 v aux_sym_6589
    refine ⟨z, N, hN, aux_sym_6804, ?_⟩
    rw [show A - z ^ N = (A - c v) + (c v - z ^ N) by ring]
    exact Ideal.add_mem _ (Ideal.pow_le_pow_right (Nat.le_succ _) (h_step_109 v aux_sym_6589)) hz
  · rw [(h_step_26621 v aux_sym_6589).2]
    exact hc1 v aux_sym_6589
  · rw [(h_step_26621 v aux_sym_6589).2]
    exact aux_sym_514 v aux_sym_6589


theorem aux_lem_17985 (hP : AuxNs770) (hB : AuxNs311 x θ a b) (hS1 : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal)
    {π L : 𝓞 F} (hπ : π ≠ 0) (h_step_14704 : L ≠ 0)
    (h_step_33640 : aux_sym_2211 π ≤ 7 * θ) (aux_sym_829 : aux_sym_2211 L ≤ 8 * θ)
    (h_step_26621 : ∀ v ∈ S, aux_sym_61 v (![b, a, a] f.aux_sym_288) + f.k * aux_sym_61 v π ≤ aux_sym_61 v L) :
    ∃ n E : 𝓞 F, n ≠ 0 ∧ E ≠ 0 ∧ n * L = π ^ f.k * (E * ![b, a, a] f.aux_sym_288) ∧
      aux_sym_2211 n ≤ ((21 * f.k + 20 : ℕ) : ℝ) * θ ∧ aux_sym_2211 E ≤ ((14 * f.k + 20 : ℕ) : ℝ) * θ ∧
      (∀ v ∈ S, aux_sym_61 v n = auxDef_8222 v + 1) ∧
      ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ numberFieldIdealDef_3 F → n ∈ v.asIdeal ^ j ∧ E ∈ v.asIdeal ^ j := by
  have hθ := aux_le_lem_103 hB
  obtain ⟨-, h0⟩ := hB.eq
  obtain ⟨-, h_step_19156, -, h_step_25832, -⟩ := aux_ne_zero_lem_784 hB f.aux_sym_288
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have h_step_38340 := (aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.aux_lem_19497 F).1
  obtain ⟨Q, h_step_49587⟩ : ∃ Q, π ^ f.k * ![b, a, a] f.aux_sym_288 = Q := ⟨_, rfl⟩
  have h_step_17208 : Q ≠ 0 := h_step_49587 ▸ mul_ne_zero (pow_ne_zero _ hπ) h_step_19156
  have h_step_28002 : aux_sym_2211 Q ≤ (7 * f.k + 1) * θ := by
    have h1 := (aux_sym_5167.aux_sym_10058.AuxNs781.aux_sym_8249 F (π ^ f.k) (![b, a, a] f.aux_sym_288)).1
    have h2 := aux_le_lem_2234 π f.k
    have h3 : (f.k : ℝ) * aux_sym_2211 π ≤ f.k * (7 * θ) := mul_le_mul_of_nonneg_left h_step_33640 (by positivity)
    rw [← h_step_49587]
    nlinarith
  choose ϖ h_step_47700 hϖ using fun v : HeightOneSpectrum (𝓞 F) => aux_lem_6237 v
  have hD0 : differentIdeal ℤ (𝓞 F) ≠ ⊥ := differentIdeal_ne_bot
  have h_step_6363 : numberFieldIdealDef_3 F ≠ ⊥ := mul_ne_zero hD0 fun h => hD0 (le_bot_iff.1 (by
    rw [← Ideal.zero_eq_bot, ← h]
    exact Ideal.le_radical))
  have hQs : Ideal.span {Q} ≠ ⊥ := by rwa [Ne, Ideal.span_singleton_eq_bot]
  have hI : Ideal.span {Q} * numberFieldIdealDef_3 F ≠ ⊥ := mul_ne_zero hQs h_step_6363
  have h_step_42243 : ∀ v : HeightOneSpectrum (𝓞 F), 0 ≤ aux_sym_127 v := fun v => Real.log_nonneg (by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact v.ne_bot))
  obtain ⟨W, hW⟩ : ∃ W, ∑ v ∈ S, ((auxDef_8222 v + 2 : ℕ) : ℝ) * aux_sym_127 v +
      Real.log (Ideal.absNorm (Ideal.span {Q} * numberFieldIdealDef_3 F)) +
      ∑ w : InfinitePlace F, w.mult * Real.posLog (w ((L : F) / Q)) = W := ⟨_, rfl⟩
  have hν : (finrank ℚ F : ℝ) * (W / finrank ℚ F) = W := by field_simp
  obtain ⟨n, aux_sym_1930, hnS, h_step_42185, h_step_26374⟩ := hP F S (fun v => ϖ v ^ (auxDef_8222 v + 1)) (fun v => auxDef_8222 v + 2)
    (Ideal.span {Q} * numberFieldIdealDef_3 F) ((L : F) / Q) (W / finrank ℚ F) hI (by rw [hν, ← hW])
  have hon : ∀ v ∈ S, aux_sym_61 v n = auxDef_8222 v + 1 := fun v aux_sym_6589 => by
    have hc : ϖ v ^ (auxDef_8222 v + 1) ≠ 0 := pow_ne_zero _ (h_step_47700 v)
    have ho : aux_sym_61 v (ϖ v ^ (auxDef_8222 v + 1)) = auxDef_8222 v + 1 := by rw [aux_lem_108 v (h_step_47700 v), hϖ v, mul_one]
    have := aux_lem_32934 v hc (by rw [ho]; exact hnS v aux_sym_6589)
    rw [this.2, ho]
  have h_step_41545 : ∀ v, aux_sym_61 v Q = f.k * aux_sym_61 v π + aux_sym_61 v (![b, a, a] f.aux_sym_288) := fun v => by
    rw [← h_step_49587, aux_lem_136 v (pow_ne_zero _ hπ) h_step_19156, aux_lem_108 v hπ]
  have h_step_16473 : ∀ v ∉ S, ∀ j, v.asIdeal ^ j ∣ numberFieldIdealDef_3 F → n ∈ v.asIdeal ^ (aux_sym_61 v Q + j) := fun v aux_sym_6589 j hj =>
    h_step_42185 v aux_sym_6589 _ (by rw [pow_add]; exact mul_dvd_mul (pow_multiplicity_dvd _ _) hj)
  have aux_sym_2075 : Q ∣ n * L := aux_lem_14203 h_step_17208 (mul_ne_zero aux_sym_1930 h_step_14704) fun v => by
    rw [aux_lem_136 v aux_sym_1930 h_step_14704]
    by_cases aux_sym_6589 : v ∈ S
    · rw [h_step_41545 v, hon v aux_sym_6589]
      have := h_step_26621 v aux_sym_6589
      omega
    · have := (aux_iff_lem_122 v aux_sym_1930 _).1 (h_step_16473 v aux_sym_6589 0 (by simp))
      omega
  obtain ⟨E, hE⟩ := aux_sym_2075
  have h_step_4308 : E ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hE
    exact mul_ne_zero aux_sym_1930 h_step_14704 hE
  have hEF : ((E : 𝓞 F) : F) = (n : F) * ((L : F) / Q) := by
    have hQF : ((Q : 𝓞 F) : F) ≠ 0 := by exact_mod_cast h_step_17208
    have := congrArg (fun t : 𝓞 F => (t : F)) hE
    simp only [map_mul] at this
    rw [mul_div_assoc', eq_div_iff hQF]
    linear_combination -this
  have hcR := (aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.aux_lem_19497 F).2.1
  have h_step_30850 : 0 ≤ W := by
    rw [← hW]
    refine add_nonneg (add_nonneg (Finset.sum_nonneg fun v _ => mul_nonneg (by positivity) (h_step_42243 v))
      (Real.log_nonneg ?_)) (Finset.sum_nonneg fun w _ => mul_nonneg (by positivity) (Real.posLog_nonneg))
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (by rw [Ne, Ideal.absNorm_eq_zero_iff]; exact hI)
  have h_step_32225 : W / finrank ℚ F ≤ (7 * f.k + 15) * θ + 2 * numberFieldFinrankLogDef_102 F := by
    have h1 := finrank_sum_le_lem_2 (S := S) hB (g := fun v => auxDef_8222 v + 2) fun v aux_sym_6589 => by
      have h3 := aux_le_lem_3795 hB v
      have h4 : 1 ≤ aux_sym_61 v (a * b * (a + b)) := (aux_iff_lem_122 v h0 1).1 (by rw [pow_one]; exact hS1 v aux_sym_6589)
      omega
    beta_reduce at h1
    have h2 := place_finrank_le_lem_14 (L := L) h_step_17208
    have h3 := finrank_ideal_le_lem_11 (F := F)
    have h_step_3798 : 0 < Ideal.absNorm (Ideal.span {Q}) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
    have h_step_10567 : 0 < Ideal.absNorm (numberFieldIdealDef_3 F) := Nat.pos_of_ne_zero (by rwa [Ne, Ideal.absNorm_eq_zero_iff])
    have h5 : (finrank ℚ F : ℝ) * (aux_sym_2211 L + aux_sym_2211 Q) ≤ finrank ℚ F * ((7 * f.k + 9) * θ) :=
      mul_le_mul_of_nonneg_left (by linarith) hd.le
    rw [div_le_iff₀ hd, ← hW, map_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    nlinarith
  have h_step_12390 : 0 ≤ W / finrank ℚ F := div_nonneg h_step_30850 hd.le
  have aux_sym_2965 : ∀ w : InfinitePlace F, w (n : F) ≤ 3 * finrankExpDef F * Real.exp (W / finrank ℚ F) ∧
      w (E : F) ≤ 3 * finrankExpDef F * Real.exp (W / finrank ℚ F) := fun w => by
    have h := h_step_26374 w
    have hw0 : 0 ≤ w (n : F) := apply_nonneg w _
    have hm1 := le_max_left 1 (w ((L : F) / Q))
    have aux_sym_3668 := le_max_right 1 (w ((L : F) / Q))
    constructor
    · nlinarith
    · rw [hEF, map_mul]
      nlinarith
  have hcR := (aux_sym_5167.aux_sym_10058.AuxNs781.AuxStruct29.aux_lem_19497 F).2.1
  have h_step_2515 : Real.log (finrankExpDef F) = Real.log 2 + 2 * Real.log (finrank ℚ F) + numberFieldFinrankLogDef_102 F := by
    unfold finrankExpDef
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp,
      Real.log_pow]
    push_cast
    ring
  have h_step_40286 : 0 ≤ Real.log (finrank ℚ F) := Real.log_nonneg (by exact_mod_cast Module.finrank_pos)
  have aux_sym_10106 : Real.log 3 + Real.log 2 ≤ 5 := by
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
    have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
    linarith
  have aux_sym_6822 := hB.le.2.2.2
  unfold numberFieldFinrankLogDef_47 at aux_sym_6822
  push_cast at aux_sym_6822
  have h_step_35715 : 0 ≤ (f.k : ℝ) * θ := by positivity
  have hB1 : 1 ≤ 3 * finrankExpDef F * Real.exp (W / finrank ℚ F) := by nlinarith [Real.one_le_exp h_step_12390]
  have h_step_17757 : Real.log (3 * finrankExpDef F * Real.exp (W / finrank ℚ F)) =
      Real.log 3 + Real.log (finrankExpDef F) + W / finrank ℚ F := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity), Real.log_exp]
  have hsn := le_of_place_lem_124 hB1 fun w => (aux_sym_2965 w).1
  have h_step_2048 := le_of_place_lem_124 hB1 fun w => (aux_sym_2965 w).2
  rw [h_step_17757] at hsn h_step_2048
  refine ⟨n, E, aux_sym_1930, h_step_4308, by rw [hE, ← h_step_49587]; ring, ?_, ?_, hon, fun v aux_sym_6589 j hj => ⟨?_, ?_⟩⟩
  · push_cast
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  · push_cast
    nlinarith [sq_nonneg (1 + Real.log (finrank ℚ F))]
  · exact Ideal.pow_le_pow_right (Nat.le_add_left _ _) (h_step_16473 v aux_sym_6589 j hj)
  · have h1 := (aux_iff_lem_122 v aux_sym_1930 _).1 (h_step_16473 v aux_sym_6589 j hj)
    have h2 := congrArg (aux_sym_61 v) hE
    rw [aux_lem_136 v aux_sym_1930 h_step_14704, aux_lem_136 v h_step_17208 h_step_4308] at h2
    exact (aux_iff_lem_122 v h_step_4308 _).2 (by omega)


theorem aux_lem_20899 (hR : auxDef_5163) (hT : AuxNs4999) (hL : AuxNs2682) (hP : AuxNs770) {x : F} {θ : ℝ}
    {a b : 𝓞 F} {r : ℕ} {f : aux_sym_371 r} {S : Finset (HeightOneSpectrum (𝓞 F))} {m y : HeightOneSpectrum (𝓞 F) → ℕ}
    (hB : AuxNs311 x θ a b) (hf : f.isLeft)
    (hS : ∀ v ∈ S, a * b * (a + b) ∈ v.asIdeal ∧ aux_sym_61 v (![a, b, a + b] f.aux_sym_288) = aux_sym_61 v (![b, a, a] f.aux_sym_288) + m v ∧
      AuxNs1035 f (m v) (auxDef_8222 v) (y v)) :
    ∃ π A n E L : 𝓞 F, π ≠ 0 ∧ n ≠ 0 ∧ E ≠ 0 ∧ L ≠ 0 ∧
      L = (if f.shift then ![a, b, a + b] f.aux_sym_288 - A * ![b, a, a] f.aux_sym_288 else ![a, b, a + b] f.aux_sym_288) ∧
      (f.shift = false → A = 0) ∧ n * L = π ^ f.k * (E * ![b, a, a] f.aux_sym_288) ∧
      aux_sym_2211 π ≤ 7 * θ ∧ aux_sym_2211 E ≤ ((14 * f.k + 20 : ℕ) : ℝ) * θ ∧ aux_sym_2211 n ≤ ((21 * f.k + 20 : ℕ) : ℝ) * θ ∧ aux_sym_2211 A ≤ 7 * θ ∧
      aux_sym_2211 L ≤ ((if f.shift then 8 else 1 : ℕ) : ℝ) * θ ∧
      auxDef_11231 2 (π ^ f.e) ∧ auxDef_11231 2 E ∧ auxDef_11231 2 n ∧ auxDef_11231 2 A ∧
      ∀ v ∈ S, aux_sym_61 v π = y v ∧ aux_sym_61 v n = auxDef_8222 v + 1 ∧
        (f.shift = true → aux_sym_61 v (![b, a, a] f.aux_sym_288) + 1 ≤ aux_sym_61 v L ∧
          aux_sym_61 v L ≤ aux_sym_61 v (![b, a, a] f.aux_sym_288) + auxDef_8222 v + 1) := by
  have hθ := aux_le_lem_103 hB
  obtain ⟨h_step_17229, h_step_19156, h_step_25862, h_step_25832, -⟩ := aux_ne_zero_lem_784 hB f.aux_sym_288
  obtain ⟨π, hπ, h_step_33640, h_step_15837, h_step_24370⟩ := aux_lem_9604 hP hB hS
  obtain ⟨A, h_step_37854, h_step_25535, aux_sym_829, aux_sym_10768, aux_sym_5055, h_step_55136⟩ : ∃ A : 𝓞 F, (f.shift = false → A = 0) ∧
      (if f.shift then ![a, b, a + b] f.aux_sym_288 - A * ![b, a, a] f.aux_sym_288 else ![a, b, a + b] f.aux_sym_288) ≠ 0 ∧
      aux_sym_2211 (if f.shift then ![a, b, a + b] f.aux_sym_288 - A * ![b, a, a] f.aux_sym_288 else ![a, b, a + b] f.aux_sym_288) ≤
        ((if f.shift then 8 else 1 : ℕ) : ℝ) * θ ∧ aux_sym_2211 A ≤ 7 * θ ∧ auxDef_11231 2 A ∧
      ∀ v ∈ S, f.shift = true → aux_sym_61 v (![b, a, a] f.aux_sym_288) + 1 ≤
          aux_sym_61 v (if f.shift then ![a, b, a + b] f.aux_sym_288 - A * ![b, a, a] f.aux_sym_288 else ![a, b, a + b] f.aux_sym_288) ∧
        aux_sym_61 v (if f.shift then ![a, b, a + b] f.aux_sym_288 - A * ![b, a, a] f.aux_sym_288 else ![a, b, a + b] f.aux_sym_288) ≤
          aux_sym_61 v (![b, a, a] f.aux_sym_288) + auxDef_8222 v + 1 := by
    cases hs : f.shift
    · refine ⟨0, fun _ => rfl, by simpa using h_step_17229, by simpa using h_step_25862, by rw [aux_eq_zero_lem_513]; linarith,
        by simpa using (hR (𝓞 F) 2).1 0, fun _ _ h => absurd h (by simp)⟩
    · obtain ⟨A, h1, h2, h3, h4, h5⟩ := aux_lem_3381 hP hB hS hs
      refine ⟨A, fun h => absurd h (by simp), by simpa using h1, by simpa using h2, h3, ?_,
        fun v aux_sym_6589 _ => by simpa using (h5 v aux_sym_6589).2⟩
      refine aux_lem_13818 hT hL A fun v e hd _ => ?_
      by_cases aux_sym_6589 : v ∈ S
      · obtain ⟨z, N, hN, aux_sym_6804, hz⟩ := (h5 v aux_sym_6589).1
        have he := aux_le_lem_8074 v e hd
        exact ⟨z, N, Ideal.pow_le_pow_right (by omega) hN, aux_sym_6804, Ideal.pow_le_pow_right he hz⟩
      · obtain ⟨N, hN, aux_sym_6804⟩ := aux_lt_lem_868 v (e - 1)
        exact ⟨0, N, hN, aux_sym_6804, by rw [zero_pow aux_sym_6804.ne', sub_zero]; exact h4 v aux_sym_6589 e hd⟩
  have h_step_40586 : ∀ v ∈ S, aux_sym_61 v (![b, a, a] f.aux_sym_288) + f.k * aux_sym_61 v π ≤
      aux_sym_61 v (if f.shift then ![a, b, a + b] f.aux_sym_288 - A * ![b, a, a] f.aux_sym_288 else ![a, b, a + b] f.aux_sym_288) := by
    intro v aux_sym_6589
    obtain ⟨-, hm, -, -, -, h_step_45126⟩ := hS v aux_sym_6589
    rw [h_step_15837 v aux_sym_6589]
    cases hs : f.shift
    · simp only [hs, Bool.false_eq_true, if_false] at h_step_45126 ⊢
      rw [hm]
      generalize f.k * y v = Q at h_step_45126 ⊢
      omega
    · simp only [hs, if_true] at h_step_45126
      obtain ⟨-, -, hk, hy⟩ := h_step_45126
      rw [hk, hy]
      have := (h_step_55136 v aux_sym_6589 hs).1
      simp only [hs, if_true] at this ⊢
      omega
  have h_step_21241 : ((if f.shift then 8 else 1 : ℕ) : ℝ) ≤ 8 := by split_ifs <;> norm_num
  obtain ⟨n, E, hn, hE, hrel, aux_sym_7584, aux_sym_4639, on, h_step_44557⟩ :=
    aux_lem_17985 hP hB (fun v aux_sym_6589 => (hS v aux_sym_6589).1) hπ h_step_25535 h_step_33640 (le_trans aux_sym_829 (mul_le_mul_of_nonneg_right h_step_21241 hθ)) h_step_40586
  have he1 := aux_lt_lem_1169 f
  refine ⟨π, A, n, E, _, hπ, hn, hE, h_step_25535, rfl, h_step_37854, hrel, h_step_33640, aux_sym_4639, aux_sym_7584, aux_sym_10768, aux_sym_829, ?_, ?_, ?_, aux_sym_5055,
    fun v aux_sym_6589 => ⟨h_step_15837 v aux_sym_6589, on v aux_sym_6589, h_step_55136 v aux_sym_6589⟩⟩
  · refine aux_lem_29233 hT hL _ fun v e hd _ => ?_
    by_cases aux_sym_6589 : v ∈ S
    · have he := aux_le_lem_8074 v e hd
      obtain ⟨-, -, -, h_step_38403, -⟩ := hS v aux_sym_6589
      refine (aux_iff_lem_122 v (pow_ne_zero _ hπ) e).2 ?_
      rw [aux_lem_108 v hπ, h_step_15837 v aux_sym_6589]
      omega
    · exact Ideal.pow_mem_of_mem _ (h_step_24370 v aux_sym_6589 e hd) _ he1
  · refine aux_lem_29233 hT hL _ fun v e hd _ => ?_
    by_cases aux_sym_6589 : v ∈ S
    · have he := aux_le_lem_8074 v e hd
      have h1 := h_step_40586 v aux_sym_6589
      have h2 := congrArg (aux_sym_61 v) hrel
      rw [aux_lem_136 v hn h_step_25535, aux_lem_136 v (pow_ne_zero _ hπ) (mul_ne_zero hE h_step_19156), aux_lem_108 v hπ,
        aux_lem_136 v hE h_step_19156, on v aux_sym_6589] at h2
      refine (aux_iff_lem_122 v hE e).2 ?_
      generalize f.k * aux_sym_61 v π = Q at h1 h2
      omega
    · exact (h_step_44557 v aux_sym_6589 e hd).2
  · refine aux_lem_29233 hT hL _ fun v e hd _ => ?_
    by_cases aux_sym_6589 : v ∈ S
    · have he := aux_le_lem_8074 v e hd
      refine (aux_iff_lem_122 v hn e).2 ?_
      rw [on v aux_sym_6589]
      exact he
    · exact (h_step_44557 v aux_sym_6589 e hd).1

end AuxNs6836

end aux_sym_5167.Flat.AuxNs21
