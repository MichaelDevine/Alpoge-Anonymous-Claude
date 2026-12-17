module
public import Proofs.MvPolynomial.MvpolyPolyFinsetLe5

@[expose] public section

noncomputable section
namespace aux_sym_5167.AuxNs288.AuxNs4518
open MvPolynomial
open scoped Polynomial

theorem aux_sym_6626 : auxDef_11168 := by
  intro h_step_39245 h_step_12033 hSub aux_sym_812 aux_sym_7774 h_step_38639 f a htop ha hm
  obtain ⟨H, C0, hH, aux_sym_9176, h_step_24630⟩ := h_step_39245 f (1 / 60) (by norm_num)
  obtain ⟨κ, c1, e1, hκ, h_step_21035, hc1, he1, h_step_7460⟩ := aux_sym_812 f (2 / 3) 4 a htop (by norm_num) ha
  obtain ⟨cs, r, g, hcs, hr, hg, hfv⟩ := aux_sym_7774 f a htop ha hm
  obtain ⟨aux_sym_2246, aux_sym_2752⟩ := hSub 2 (by norm_num)
  rw [hm] at h_step_7460
  have h_step_44587 : ((2 / 3 : ℚ) : ℝ) = 2 / 3 := by norm_num
  have h_step_21217 : ((4 : ℚ) : ℝ) - ((2 : ℕ) : ℝ) * (2 / 3 : ℝ) = 8 / 3 := by norm_num
  have h_step_25258 : ((4 : ℚ) : ℝ) - ((2 : ℕ) : ℝ) = 2 := by norm_num
  simp only [h_step_44587] at h_step_7460
  simp only [h_step_21217, h_step_25258] at h_step_7460
  have aux_sym_9572 : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (8 / 3 : ℝ) ≤ |aeval ![u, v] ((pderiv 0)^[2] f)| := fun u v h aux_sym_6589 => (h_step_7460 u v h aux_sym_6589).1
  have aux_sym_10464 : ∀ u v : ℝ, |u - a * v ^ (2 / 3 : ℝ)| ≤ κ * v ^ (2 / 3 : ℝ) → c1 < v →
      e1 * v ^ (2 : ℝ) ≤ |aeval ![u, v] ((pderiv 1)^[2] f)| := fun u v h aux_sym_6589 => (h_step_7460 u v h aux_sym_6589).2
  simp only [Nat.cast_ofNat] at aux_sym_2752
  have h_step_39815 : 0 ≤ aux_sym_2246 := by
    have h := aux_sym_2752 0 1 0 1 0 ∅ one_pos le_rfl (fun t ht => absurd (ht.1.trans ht.2) (by norm_num))
      (by simp)
    rw [zero_div, Real.zero_rpow (by norm_num), add_zero, mul_one] at h
    simpa using h
  have hmem : ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ auxDef_6577 (2 / 3) a κ c1 ↔
      (|(z.1 : ℝ) - a * (z.2 : ℝ) ^ (2 / 3 : ℝ)| ≤ κ * (z.2 : ℝ) ^ (2 / 3 : ℝ) ∧ c1 < z.2) := by
    intro z
    simp only [auxDef_6577, Set.mem_ofPred_eq, Rat.cast_intCast, h_step_44587]
  set aux_sym_8790 : ℝ := min (min (a / 2) (1 / (2 * (a + κ)))) (1 / 2)
  have h_step_46003 : 0 < aux_sym_8790 := lt_min (lt_min (by linarith) (by positivity)) (by norm_num)
  obtain ⟨aux_sym_4323, aux_sym_3415, h_step_19795, hW⟩ := h_step_38639 g r aux_sym_8790 hr h_step_46003 hg
  obtain ⟨Cb, h_step_8670⟩ : ∃ Cb : ℝ, ∀ N B : ℝ, 1 ≤ N → 1 ≤ B → ∀ T : Finset (ℤ × ℤ),
      (∀ z ∈ T, ((z.1 : ℚ), (z.2 : ℚ)) ∈ auxDef_6577 (2 / 3) a κ c1 ∧ val H z ≠ 0 ∧ |(val f z : ℝ)| ≤ N ∧
        B ≤ (z.2 : ℝ) ∧ (z.2 : ℝ) ≤ 2 * B) → (T.card : ℝ) ≤ Cb * N ^ (10 / 11 : ℝ) :=
    ⟨_, fun N B hN hB T hT => AuxNs1208.aux_sym_55 aux_sym_9176 hκ h_step_21035 hc1 he1 h_step_39815 hcs h_step_19795
      (le_trans (min_le_left _ _) (min_le_left _ _)) (le_trans (min_le_left _ _) (min_le_right _ _))
      (min_le_right _ _) h_step_24630 aux_sym_9572 aux_sym_10464 aux_sym_2752 hfv hW hN hB T
      (fun z hz => ⟨(hmem z).1 (hT z hz).1, (hT z hz).2⟩)⟩
  obtain ⟨aux_sym_8737, hCs⟩ : ∃ aux_sym_8737 : ℝ, ∀ z : ℤ × ℤ, ((z.1 : ℚ), (z.2 : ℚ)) ∈ auxDef_6577 (2 / 3) a κ c1 →
      val H z ≠ 0 → (z.2 : ℝ) ≤ aux_sym_8737 * (1 + |(val f z : ℝ)|) ^ (2 : ℝ) := by
    refine ⟨(4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1) ^ (30 / 19 : ℝ), fun z hz h_step_21811 => ?_⟩
    rw [hmem] at hz
    have hlb := AuxNs1208.aux_le_lem_3546 hκ h_step_21035 hc1 h_step_24630 aux_sym_9572 z hz.1 hz.2 h_step_21811
    have aux_sym_10642 : (0 : ℝ) < z.2 := by linarith [hz.2]
    have hf1 : 0 ≤ |(val f z : ℝ)| := abs_nonneg _
    have h_step_23260 : 0 ≤ 4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) := by positivity
    have hb : (z.2 : ℝ) ^ (19 / 30 : ℝ) ≤
        4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1 * (1 + |(val f z : ℝ)|) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ he1]
      linarith only [hlb, h_step_23260]
    calc (z.2 : ℝ) = ((z.2 : ℝ) ^ (19 / 30 : ℝ)) ^ (30 / 19 : ℝ) := by
          rw [← Real.rpow_mul aux_sym_10642.le]; norm_num
      _ ≤ (4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1 * (1 + |(val f z : ℝ)|)) ^ (30 / 19 : ℝ) :=
          Real.rpow_le_rpow (by positivity) hb (by norm_num)
      _ = (4 * C0 ^ 2 * (2 + a + κ) ^ (1 / 30 : ℝ) / e1) ^ (30 / 19 : ℝ) *
          (1 + |(val f z : ℝ)|) ^ (30 / 19 : ℝ) := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity)
  refine ⟨κ, c1, hκ, by linarith, ?_⟩
  apply h_step_12033 f H _ (1 / 11) (max aux_sym_8737 Cb) 2 hH (by norm_num)
  · intro z hz
    have h2 : c1 < ((z.2 : ℚ) : ℝ) := hz.2
    have h3 : (1 : ℝ) < ((z.2 : ℚ) : ℝ) := by linarith
    exact_mod_cast h3.le
  · intro z hz h_step_21811
    exact (hCs z hz h_step_21811).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · intro N B hN hB T hT
    rw [show (1 : ℝ) - 1 / 11 = 10 / 11 by norm_num]
    exact (h_step_8670 N B hN hB T hT).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end aux_sym_5167.AuxNs288.AuxNs4518
