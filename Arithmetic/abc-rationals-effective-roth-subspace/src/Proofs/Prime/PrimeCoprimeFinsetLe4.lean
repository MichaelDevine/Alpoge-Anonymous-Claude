import Proofs.Polynomial.PolyPowerSeriesPrime3

section

noncomputable section
namespace aux_sym_4781.aux_sym_9190.AuxNs276

private lemma aux_le_lem_6229 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    (n : ℤ) :
    w (n : L) ≤ 1 :=
  hw.apply_intCast_le_one (by simp) (by simp) (fun a => w.map_neg a)

private lemma le_of_prime_lem_27 {L : Type} [Field L] {w : AbsoluteValue L ℝ} {q n : ℕ} (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) = (q : ℝ)⁻¹) (hn : ¬ q ∣ n) : 1 ≤ w (n : L) := by
  have hcop : Nat.Coprime n q := ((Nat.Prime.coprime_iff_not_dvd hq).mpr hn).symm
  have h_step_20222 := Nat.gcd_eq_gcd_ab n q
  rw [hcop.gcd_eq_one] at h_step_20222
  have hL : (1 : L) = (n : L) * (Nat.gcdA n q : L) + (q : L) * (Nat.gcdB n q : L) := by
    have h := congrArg (Int.cast : ℤ → L) h_step_20222
    push_cast at h
    exact h
  have h_step_44071 : (q : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ (by exact_mod_cast hq.one_lt)
  by_contra hle
  have hlt := not_le.mp hle
  have h1 : w ((n : L) * (Nat.gcdA n q : L)) < 1 := by
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (aux_le_lem_6229 hw _)) hlt
  have h2 : w ((q : L) * (Nat.gcdB n q : L)) < 1 := by
    rw [map_mul, hwq]
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by positivity) (aux_le_lem_6229 hw _)) h_step_44071
  have := hw ((n : L) * (Nat.gcdA n q : L)) ((q : L) * (Nat.gcdB n q : L))
  rw [← hL, map_one] at this
  exact absurd (lt_of_le_of_lt this (max_lt h1 h2)) (lt_irrefl 1)

private lemma aux_le_lem_3261 {L : Type} [Field L] [CharZero L] {w : AbsoluteValue L ℝ} {q : ℕ}
    (hq : q.Prime)
    (hw : IsNonarchimedean w) (hwq : w (q : L) = (q : ℝ)⁻¹) {r : ℚ} (hr : ¬ q ∣ r.den) :
        w (r : L) ≤ 1 := by
  rw [Rat.cast_def, map_div₀]
  have hden := le_of_prime_lem_27 (L := L) hq hw hwq hr
  rw [div_le_one (by linarith)]
  exact (aux_le_lem_6229 hw r.num).trans hden

private lemma of_prime_lem_38 {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den)
    (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a + b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.add_den_dvd a b))).elim ha hb

private lemma of_prime_lem_119 {q : ℕ} (hq : q.Prime) {a b : ℚ} (ha : ¬ q ∣ a.den)
    (hb : ¬ q ∣ b.den) :
    ¬ q ∣ (a * b).den :=
  fun h => (hq.dvd_mul.mp (h.trans (Rat.mul_den_dvd a b))).elim ha hb

private lemma of_prime_lem_5 {q : ℕ} (hq : q.Prime) {e f : ℚ} (k : ℕ) (he : ¬ q ∣ e.den)
    (hf : ¬ q ∣ f.den) : ¬ q ∣ (e + k * f).den := by
  refine of_prime_lem_38 hq he (of_prime_lem_119 hq ?_ hf)
  simpa using hq.one_lt.ne'

private lemma sum_lt_lem_25 {L : Type} [Field L] {w : AbsoluteValue L ℝ} (hw : IsNonarchimedean w)
    {s : Finset ℕ}
    (hs : s.Nonempty) (t : ℕ → L) {C : ℝ} (ht : ∀ i ∈ s, w (t i) < C) : w (∑ i ∈ s, t i) < C := by
  obtain ⟨b, hb, hle⟩ := hw.finset_image_add_of_nonempty t hs
  exact lt_of_le_of_lt hle (ht b hb)

theorem aux_lem_11641 : primeFinsetSumDef := by
  intro L _ _ w q N ρ j z aux_sym_4731 e f hq hw hwq hρ hf h_step_18726 hG h_step_39864 aux_sym_6646 heq
  set G := ∑ i ∈ Finset.range (N + 1), (i : L) * z i with h_step_15761
  have aux_sym_8036 : (Finset.range (N + 1)).Nonempty := ⟨0, by simp⟩
  obtain ⟨k₀, hk₀, hmax⟩ := Finset.exists_max_image (Finset.range (N + 1)) (fun k => w (z k)) aux_sym_8036
  have h_step_35133 : z k₀ ≠ 0 := by
    intro h0
    apply hG
    refine Finset.sum_eq_zero fun i hi => ?_
    have hle : w (z i) ≤ 0 := by simpa [h0] using hmax i hi
    have hzi : z i = 0 := by
      by_contra hzi
      exact absurd (w.pos hzi) (not_lt.mpr hle)
    rw [hzi, mul_zero]
  have h_step_6687 : k₀ ≤ N := Finset.mem_range_succ_iff.mp hk₀
  obtain ⟨he₀, hv₀, -⟩ := aux_sym_6646 k₀ h_step_6687 h_step_35133
  have h_step_51548 : 0 < w G := w.pos hG
  set μ : ℚ := e k₀ + k₀ * f with hμ
  set t : ℕ → L := fun i => z i * (aux_sym_4731 i - ρ * e i) + ρ *
      (z i * (((e i + i * f : ℚ) : L) - (μ : L))) with ht
  have hsum : ∑ i ∈ Finset.range (N + 1), t i
      = ∑ i ∈ Finset.range (N + 1), z i * aux_sym_4731 i + ρ * f * G - ρ * μ * ∑ i ∈ Finset.range (N + 1),
          z i := by
    rw [h_step_15761, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [ht]
    push_cast
    ring
  rw [h_step_18726, mul_zero, sub_zero] at hsum
  have h_step_2030 : G * (j - ρ * f) = -∑ i ∈ Finset.range (N + 1), t i := by
    rw [hsum]
    linear_combination heq
  have hlt : w (G * (j - ρ * f)) < w G := by
    rw [h_step_2030, w.map_neg]
    refine sum_lt_lem_25 hw ⟨0, by simp⟩ t fun i hi => ?_
    have aux_sym_11024 : i ≤ N := Finset.mem_range_succ_iff.mp hi
    by_cases hzi : z i = 0
    · simpa [ht, hzi] using h_step_51548
    obtain ⟨aux_sym_5070, h_step_41242, h_step_19398⟩ := aux_sym_6646 i aux_sym_11024 hzi
    have hzpos : 0 < w (z i) := w.pos hzi
    have h1 : w (z i * (aux_sym_4731 i - ρ * e i)) < w G := by
      rw [map_mul]
      exact lt_of_lt_of_le (mul_lt_of_lt_one_right hzpos h_step_19398) (h_step_39864 i aux_sym_11024)
    have h2 : w (ρ * (z i * (((e i + i * f : ℚ) : L) - (μ : L)))) < w G := by
      by_cases aux_sym_6589 : e i + i * f = μ
      · simpa [aux_sym_6589] using h_step_51548
      have h_step_19432 : (1 : ℝ) < q := by exact_mod_cast hq.one_lt
      have h_step_4398 : w (z i) < w (z k₀) := by
        refine lt_of_le_of_ne (hmax i hi) fun h_step_52580 => aux_sym_6589 ?_
        rw [h_step_41242, hv₀] at h_step_52580
        have hr := le_antisymm ((Real.rpow_le_rpow_left_iff h_step_19432).mp h_step_52580.le)
          ((Real.rpow_le_rpow_left_iff h_step_19432).mp h_step_52580.ge)
        exact_mod_cast neg_injective hr
      have hdiff : w (((e i + i * f : ℚ) : L) - (μ : L)) ≤ 1 := by
        rw [← Rat.cast_sub]
        refine aux_le_lem_3261 hq hw hwq ?_
        rw [sub_eq_add_neg]
        refine of_prime_lem_38 hq (of_prime_lem_5 hq i aux_sym_5070 hf) ?_
        rw [Rat.neg_den]
        exact of_prime_lem_5 hq k₀ he₀ hf
      rw [map_mul, map_mul]
      calc w ρ * (w (z i) * w (((e i + i * f : ℚ) : L) - (μ : L))) ≤ 1 * (w (z i) * 1) := by
            gcongr
        _ < w (z k₀) := by rw [one_mul, mul_one]; exact h_step_4398
        _ ≤ w G := h_step_39864 k₀ h_step_6687
    exact lt_of_le_of_lt (hw _ _) (max_lt h1 h2)
  rw [map_mul] at hlt
  exact (mul_lt_iff_lt_one_right h_step_51548).mp hlt

end aux_sym_4781.aux_sym_9190.AuxNs276
