module

public import Proofs.Weierstrass.WeierstrassGaloisIntermediateField9

@[expose] public section

namespace AuxNs3019.AuxNs4284

open aux_sym_4157 IsDedekindDomain NumberField Real Module

variable {F : Type} [Field F] [NumberField F]

private lemma aux_iff_lem_819 (v : HeightOneSpectrum (𝓞 F)) (x : F) :
    aux_sym_7900 v x < 0 ↔ 1 < v.valuation F x := by
  by_cases hx : v.valuation F x = 0
  · simp [aux_sym_7900, hx]
  · rw [aux_sym_7900, neg_lt_zero, WithZero.lt_log_iff_exp_lt hx, WithZero.exp_zero]

private lemma aux_le_lem_6143 (v : HeightOneSpectrum (𝓞 F)) : 0 ≤ aux_sym_7900 v (6 : F) := by
  have h : v.valuation F (6 : F) ≤ 1 := by
    exact_mod_cast v.valuation_le_one (K := F) (6 : 𝓞 F)
  rw [aux_sym_7900, neg_nonneg]
  by_cases h0 : v.valuation F (6 : F) = 0
  · simp [h0]
  · rwa [WithZero.log_le_iff_le_exp h0, WithZero.exp_zero]

private lemma aux_sym_9974 {p : ℕ} (hp : p.Prime) {o r s : ℤ} (hs : 0 ≤ s)
    (h₀ : 0 ≤ o → r ≤ 12 * (p - 1) * s)
    (h₁ : o < 0 → r ≤ (p - 1) * o ∨ p * r = -(p - 1) * o) :
    (p + 1) * (if o < 0 then 1 else 0) ≤ 2 * max (-o) 0 - r + 12 * (p - 1) * s := by
  have hp2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
  have h12 : 0 ≤ 12 * ((p : ℤ) - 1) * s := mul_nonneg (by linarith) hs
  split_ifs with ho
  · rw [max_eq_left (by omega)]
    rcases h₁ ho with h | h
    · nlinarith
    · have hcop : IsCoprime (p : ℤ) (p - 1) := ⟨1, -1, by ring⟩
      obtain ⟨m, hm⟩ : (p : ℤ) ∣ -o := hcop.dvd_of_dvd_mul_left ⟨r, by linarith⟩
      have hr : r = (p - 1) * m := by
        refine mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) ?_
        rw [h, neg_mul, ← mul_neg, hm]
        ring
      have hm1 : 1 ≤ m := by nlinarith
      rw [hm, hr]
      nlinarith
  · rw [max_eq_right (by omega)]
    linarith [h₀ (by omega)]
private lemma log_le_of_ring_hom_prime_lem (hsum : AuxNs788) {B : ℝ} {p : ℕ} {j ρ : F}
    (hp : p.Prime) (hρ : ρ ≠ 0) (h_step_26621 : ∀ w, numberFieldDef_10 p j ρ w)
    (h_step_13798 : ∀ σ : F →+* ℂ, 1 ≤ B * (p : ℝ) ^ 12 * max 1 ‖σ j‖ * ‖σ ρ‖) :
    finrankIdealLogDef_4 j ≤ 2 / (p + 1) * ht j + (|log B| + 12 + 12 * log 6) := by
  obtain ⟨h_step_17731, -, h_step_10693⟩ := hsum F j
  obtain ⟨h_step_26771, h_step_33920, -⟩ := hsum F ρ
  obtain ⟨h_step_14762, h_step_8951, -⟩ := hsum F 6
  have h_step_8951 := h_step_8951 (by norm_num)
  have h_step_33920 := h_step_33920 hρ
  set L : HeightOneSpectrum (𝓞 F) → ℝ := fun v => log (Ideal.absNorm v.asIdeal)
  have hL : ∀ v, 0 ≤ L v := fun v => Real.log_natCast_nonneg _
  set S := ((h_step_17731.union h_step_26771).union h_step_14762).toFinset
  have hS : ∀ f : HeightOneSpectrum (𝓞 F) → ℝ,
      (∀ v, f v ≠ 0 → aux_sym_7900 v j ≠ 0 ∨ aux_sym_7900 v ρ ≠ 0 ∨ aux_sym_7900 v (6 : F) ≠ 0) →
      ∑ᶠ v, f v = ∑ v ∈ S, f v := fun f hf =>
    finsum_eq_sum_of_support_subset f fun v aux_sym_6589 => by
      simp only [S, Set.Finite.coe_toFinset, Set.mem_union, Function.mem_support]
      rcases hf v aux_sym_6589 with h | h | h <;> tauto
  have h_step_4650 : ∑ᶠ (v) (_ : 1 < v.valuation F j), L v =
      ∑ v ∈ S, if aux_sym_7900 v j < 0 then L v else 0 := by
    simp_rw [finsum_eq_if, ← aux_iff_lem_819]
    refine hS _ fun v aux_sym_6589 => Or.inl ?_
    split_ifs at aux_sym_6589 with h
    · exact h.ne
    · exact absurd rfl aux_sym_6589
  have h_step_19219 : ∑ᶠ v, max (-(aux_sym_7900 v j : ℝ)) 0 * L v = ∑ v ∈ S, max (-(aux_sym_7900 v j : ℝ)) 0 * L v :=
    hS _ fun v aux_sym_6589 => Or.inl fun h => aux_sym_6589 (by simp [h])
  have h_step_23227 : ∑ᶠ v, (aux_sym_7900 v ρ : ℝ) * L v = ∑ v ∈ S, (aux_sym_7900 v ρ : ℝ) * L v :=
    hS _ fun v aux_sym_6589 => Or.inr (Or.inl fun h => aux_sym_6589 (by simp [h]))
  have h_step_54965 : ∑ᶠ v, (aux_sym_7900 v (6 : F) : ℝ) * L v = ∑ v ∈ S, (aux_sym_7900 v (6 : F) : ℝ) * L v :=
    hS _ fun v aux_sym_6589 => Or.inr (Or.inr fun h => aux_sym_6589 (by simp [h]))
  have aux_sym_2202 : ∀ v, ((p : ℝ) + 1) * (if aux_sym_7900 v j < 0 then L v else 0) ≤
      2 * (max (-(aux_sym_7900 v j : ℝ)) 0 * L v) - (aux_sym_7900 v ρ : ℝ) * L v +
        12 * (p - 1) * ((aux_sym_7900 v (6 : F) : ℝ) * L v) := by
    intro v
    have hz := Int.cast_le (R := ℝ).2 (aux_sym_9974 hp (aux_le_lem_6143 v) (h_step_26621 v).1 (h_step_26621 v).2)
    push_cast at hz
    have := mul_le_mul_of_nonneg_right hz (hL v)
    split_ifs at this ⊢ <;> linarith
  have key := Finset.sum_le_sum fun v (_ : v ∈ S) => aux_sym_2202 v
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← Finset.mul_sum, ← h_step_4650, ← h_step_19219, ← h_step_23227, ← h_step_54965, h_step_8951, h_step_33920] at key
  set d : ℝ := (finrank ℚ F : ℝ) with h_step_42880
  have hd : 0 < d := Nat.cast_pos.2 Module.finrank_pos
  have hcard : ∀ c : ℝ, ∑ _σ : F →+* ℂ, c = d * c := fun c => by
    rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
  have aux_sym_10106 : ∑ σ : F →+* ℂ, log ‖σ 6‖ = d * log 6 := by
    rw [← hcard]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [map_ofNat]
    norm_num
  have hσ : ∀ σ : F →+* ℂ, -log ‖σ ρ‖ ≤ log B + 12 * log p + log (max 1 ‖σ j‖) := by
    intro σ
    have hn : 0 < ‖σ ρ‖ := norm_pos_iff.2 ((map_ne_zero σ).2 hρ)
    have hM : 0 < max 1 ‖σ j‖ := lt_max_of_lt_left one_pos
    have hpp : (0 : ℝ) < (p : ℝ) ^ 12 := pow_pos (Nat.cast_pos.2 hp.pos) 12
    have hX : 0 < (p : ℝ) ^ 12 * (max 1 ‖σ j‖ * ‖σ ρ‖) := mul_pos hpp (mul_pos hM hn)
    have h1 : 1 ≤ B * ((p : ℝ) ^ 12 * (max 1 ‖σ j‖ * ‖σ ρ‖)) := by
      simpa only [mul_assoc] using h_step_13798 σ
    have hB : 0 < B := (pos_iff_pos_of_mul_pos (one_pos.trans_le h1)).2 hX
    have aux_sym_5417 := Real.log_le_log one_pos h1
    rw [Real.log_one, Real.log_mul hB.ne' hX.ne', Real.log_mul hpp.ne' (mul_pos hM hn).ne',
      Real.log_mul hM.ne' hn.ne', Real.log_pow] at aux_sym_5417
    push_cast at aux_sym_5417
    linarith
  have h_step_46986 : -∑ σ : F →+* ℂ, log ‖σ ρ‖ ≤
      d * (log B + 12 * log p) + ∑ σ : F →+* ℂ, log (max 1 ‖σ j‖) := by
    rw [← Finset.sum_neg_distrib, ← hcard, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun σ _ => by linarith [hσ σ]
  have h_step_3737 : 0 ≤ ∑ σ : F →+* ℂ, log (max 1 ‖σ j‖) :=
    Finset.sum_nonneg fun σ _ => Real.log_nonneg (le_max_left _ _)
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp.one_lt.le
  have h_step_45122 : log p ≤ p - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have h_step_7659 : 0 ≤ log (6 : ℝ) := Real.log_nonneg (by norm_num)
  have hK : log B + 12 * log p + 12 * (p - 1) * log 6 ≤
      (p + 1) * (|log B| + 12 + 12 * log 6) := by
    nlinarith [le_abs_self (log B), abs_nonneg (log B)]
  have h_step_2288 := mul_le_mul_of_nonneg_left hK hd.le
  rw [aux_sym_10106] at key
  rw [finrankIdealLogDef_4, ht, ← h_step_42880, div_le_iff₀ hd]
  have hsplit : (2 / ((p : ℝ) + 1) * (Height.logHeight₁ j / d) + (|log B| + 12 + 12 * log 6)) *
      d = (2 * Height.logHeight₁ j + d * ((p + 1) * (|log B| + 12 + 12 * log 6))) / (p + 1) := by
    field_simp
  rw [hsplit, le_div_iff₀ (by positivity)]
  nlinarith

private lemma log_le_lem_13 :
    |log (auxDef_10402 : ℝ)| + 12 + 12 * log 6 ≤ auxDef_6670 := by
  have h_step_34886 : log (auxDef_10402 : ℝ) = 62 * log 2 := by
    rw [auxDef_10402, Nat.cast_pow, Real.log_pow]
    norm_num
  have aux_sym_10106 : log ((6 : ℝ) ^ 12) ≤ log ((2 : ℝ) ^ 32) := Real.log_le_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at aux_sym_10106
  have h2 := Real.log_two_lt_d9
  rw [h_step_34886, abs_of_pos (by positivity), auxDef_6670]
  push_cast at aux_sym_10106 ⊢
  linarith

theorem aux_lem_27712 : auxDef_1913 := by
  intro hsum F _ _ p j ρ hp _ hρ h_step_26621 h_step_13798
  refine (log_le_of_ring_hom_prime_lem hsum hp hρ h_step_26621 h_step_13798).trans ?_
  gcongr
  exact log_le_lem_13

end AuxNs3019.AuxNs4284
