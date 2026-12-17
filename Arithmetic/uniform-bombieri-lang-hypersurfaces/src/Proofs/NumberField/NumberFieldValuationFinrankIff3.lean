module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField9

public section

namespace AuxNs3019.AuxNs4284

open aux_sym_4157 IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma aux_iff_lem_295 (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    1 < v.valuation F x ↔ aux_sym_7900 v x < 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [aux_sym_7900]
  · rw [aux_sym_7900, neg_lt_zero, ← WithZero.log_one,
      WithZero.log_lt_log one_ne_zero ((Valuation.ne_zero_iff _).2 hx)]

private lemma aux_le_lem_1106 (v : HeightOneSpectrum (𝓞 F)) (n : ℕ) :
    0 ≤ aux_sym_7900 v (n : F) := by
  have h : v.valuation F (n : F) ≤ 1 := by
    simpa using v.valuation_le_one (K := F) (n : 𝓞 F)
  rcases eq_or_ne (v.valuation F (n : F)) 0 with h0 | h0
  · simp [aux_sym_7900, h0]
  · rw [aux_sym_7900, neg_nonneg, ← WithZero.log_one]
    exact (WithZero.log_le_log h0 one_ne_zero).2 h

private lemma aux_le_lem_457 {p : ℕ} (hp : 2 ≤ p) {a b : ℤ} (hb : 0 ≤ b)
    (h : a < 0 → (p : ℤ) ∣ a ∨ -((p : ℤ) ^ 2 - 1) * a ≤ 12 * b) :
    (if a < 0 then 1 else 0 : ℝ) ≤ max (-(a : ℝ)) 0 / p + 12 * b / ((p : ℝ) ^ 2 - 1) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
  have h1 : 0 ≤ max (-(a : ℝ)) 0 / p := div_nonneg (le_max_right _ _) (by positivity)
  have h2 : 0 ≤ 12 * (b : ℝ) / ((p : ℝ) ^ 2 - 1) := div_nonneg (by positivity) hq.le
  split_ifs with ha
  · rcases h ha with hd | hd
    · have hle : (p : ℤ) ≤ -a := Int.le_of_dvd (by omega) (dvd_neg.2 hd)
      have : 1 ≤ max (-(a : ℝ)) 0 / p := by
        rw [le_div_iff₀ (by positivity), one_mul]
        exact le_max_of_le_left (by exact_mod_cast hle)
      linarith
    · have : 1 ≤ 12 * (b : ℝ) / ((p : ℝ) ^ 2 - 1) := by
        rw [le_div_iff₀ hq, one_mul]
        have hd' : -((p : ℝ) ^ 2 - 1) * a ≤ 12 * b := by exact_mod_cast hd
        have ha' : (a : ℝ) ≤ -1 := by exact_mod_cast (by omega : a ≤ -1)
        nlinarith
      linarith
  · linarith

theorem aux_lem_27383 : auxDef_13197 := by
  intro hS F _ _ p j hp hj
  classical
  rw [finrankIdealLogDef_4, ht]
  obtain ⟨h_step_17731, -, h_step_10693⟩ := hS F j
  have hp0 : (p : F) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  obtain ⟨hfp, aux_sym_8200, -⟩ := hS F (p : F)
  have hd : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hq : 0 < (p : ℝ) ^ 2 - 1 := by nlinarith
  set N : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have aux_sym_6804 : ∀ v, 0 ≤ N v := fun v => Real.log_natCast_nonneg _
  set s := (h_step_17731.union hfp).toFinset
  have hsj : ∀ v, v ∉ s → aux_sym_7900 v j = 0 := fun v aux_sym_6589 => by
    by_contra h; exact aux_sym_6589 (by simp [s, h])
  have aux_sym_2720 : ∀ v, v ∉ s → aux_sym_7900 v (p : F) = 0 := fun v aux_sym_6589 => by
    by_contra h; exact aux_sym_6589 (by simp [s, h])
  have h_step_52772 : (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F j), N v) =
      ∑ v ∈ s, if aux_sym_7900 v j < 0 then N v else 0 := by
    simp_rw [finsum_eq_if, aux_iff_lem_295]
    refine finsum_eq_sum_of_support_subset _ fun v aux_sym_6589 => ?_
    by_contra h
    simp [hsj v h] at aux_sym_6589
  have h_step_13691 : (∑ᶠ v : HeightOneSpectrum (𝓞 F), max (-(aux_sym_7900 v j : ℝ)) 0 * N v) =
      ∑ v ∈ s, max (-(aux_sym_7900 v j : ℝ)) 0 * N v := by
    refine finsum_eq_sum_of_support_subset _ fun v aux_sym_6589 => ?_
    by_contra h
    simp [hsj v h] at aux_sym_6589
  have hprime : (∑ᶠ v : HeightOneSpectrum (𝓞 F), (aux_sym_7900 v (p : F) : ℝ) * N v) =
      ∑ v ∈ s, (aux_sym_7900 v (p : F) : ℝ) * N v := by
    refine finsum_eq_sum_of_support_subset _ fun v aux_sym_6589 => ?_
    by_contra h
    simp [aux_sym_2720 v h] at aux_sym_6589
  have h_step_45122 : ∑ v ∈ s, (aux_sym_7900 v (p : F) : ℝ) * N v = finrank ℚ F * log p := by
    rw [← hprime, aux_sym_8200 hp0]
    simp [Embeddings.card]
  have h_step_4221 : 0 ≤ ∑ σ : F →+* ℂ, log (max 1 ‖σ j‖) :=
    Finset.sum_nonneg fun σ _ => Real.log_nonneg (le_max_left _ _)
  have hlt : ∑ v ∈ s, max (-(aux_sym_7900 v j : ℝ)) 0 * N v ≤ Height.logHeight₁ j := by
    rw [h_step_10693, ← h_step_13691]
    linarith
  have hsum : (∑ᶠ (v : HeightOneSpectrum (𝓞 F)) (_ : 1 < v.valuation F j), N v) ≤
      Height.logHeight₁ j / p + 12 * (finrank ℚ F * log p) / ((p : ℝ) ^ 2 - 1) := by
    rw [h_step_52772, ← h_step_45122]
    calc (∑ v ∈ s, if aux_sym_7900 v j < 0 then N v else 0)
        ≤ ∑ v ∈ s, (max (-(aux_sym_7900 v j : ℝ)) 0 / p +
            12 * (aux_sym_7900 v (p : F) : ℝ) / ((p : ℝ) ^ 2 - 1)) * N v := by
          refine Finset.sum_le_sum fun v _ => ?_
          have := mul_le_mul_of_nonneg_right
            (aux_le_lem_457 hp.two_le (aux_le_lem_1106 v p) (hj v)) (aux_sym_6804 v)
          split_ifs at this ⊢ <;> linarith
      _ = (∑ v ∈ s, max (-(aux_sym_7900 v j : ℝ)) 0 * N v) / p +
            12 * (∑ v ∈ s, (aux_sym_7900 v (p : F) : ℝ) * N v) / ((p : ℝ) ^ 2 - 1) := by
          rw [Finset.sum_div, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun v _ => ?_
          ring
      _ ≤ _ := by gcongr
  have aux_sym_5417 : 12 * log p / ((p : ℝ) ^ 2 - 1) ≤ 12 := by
    rw [div_le_iff₀ hq]
    have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < p)
    nlinarith
  calc _ ≤ (Height.logHeight₁ j / p + 12 * (finrank ℚ F * log p) / ((p : ℝ) ^ 2 - 1)) /
        finrank ℚ F := by gcongr
    _ = 1 / p * (Height.logHeight₁ j / finrank ℚ F) + 12 * log p / ((p : ℝ) ^ 2 - 1) := by
        field_simp
    _ ≤ _ := by
        have h80 : ((auxDef_6670 : ℕ) : ℝ) = 80 := by norm_num [auxDef_6670]
        linarith

end AuxNs3019.AuxNs4284
