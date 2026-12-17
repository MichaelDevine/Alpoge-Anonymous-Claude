module
public import Proofs.Weierstrass.MeasureIntegrableIntegral

public section

namespace AuxNs3019

open aux_sym_4157 WeierstrassCurve

private def weierstrassDef_35 (a b : ℤ) : WeierstrassCurve ℤ := ⟨0, b - a, 0, -(a * b), 0⟩

private lemma aux_eq_lem_13228 (a b : ℤ) :
    (weierstrassDef_35 a b).c₄ = 16 * (a ^ 2 + a * b + b ^ 2) := by
  simp only [weierstrassDef_35, c₄, b₂, b₄]
  ring

private lemma aux_eq_lem_2672 (a b : ℤ) :
    (weierstrassDef_35 a b).Δ = 16 * (a * b * (a + b)) ^ 2 := by
  simp only [weierstrassDef_35, Δ, b₂, b₄, b₆, b₈]
  ring

private lemma aux_lem_12126 (a b : ℤ) (h : IsCoprime a b) :
    IsCoprime (a ^ 2 + a * b + b ^ 2) (a * b * (a + b)) := by
  refine IsCoprime.mul_right (IsCoprime.mul_right ?_ ?_) ?_
  · have h1 : IsCoprime (b ^ 2 + a * (a + b)) a := (h.symm.pow_left).add_mul_left_left (a + b)
    convert h1 using 1
    ring
  · have h1 : IsCoprime (a ^ 2 + b * (a + b)) b := (h.pow_left).add_mul_left_left (a + b)
    convert h1 using 1
    ring
  · have h2 : IsCoprime a (a + b) := by
      convert h.add_mul_left_right 1 using 1
      ring
    have h3 : IsCoprime b (a + b) := by
      convert h.symm.add_mul_left_right 1 using 1
      ring
    have h1 : IsCoprime (-(a * b) + (a + b) * (a + b)) (a + b) :=
      ((h2.mul_left h3).neg_left).add_mul_left_left (a + b)
    convert h1 using 1
    ring

private lemma aux_lem_1001 {m n g : ℤ} (h : IsCoprime m n) (h1 : g ∣ 16 * m)
    (h2 : g ∣ 16 * n ^ 2) : g ∣ 16 := by
  obtain ⟨u, w, huw⟩ := h.pow_right (n := 2)
  have e : (16 : ℤ) = u * (16 * m) + w * (16 * n ^ 2) := by linear_combination -16 * huw
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right h1 u) (dvd_mul_of_dvd_right h2 w)

private lemma aux_eq_lem_6530 (aux_sym_10046 Δ h_step_254 Δ' : ℤ) (v : ℚ) (aux_sym_6589 : v ≠ 0)
    (hc : (h_step_254 : ℚ) = v ^ 4 * aux_sym_10046) (hd : (Δ' : ℚ) = v ^ 12 * Δ) (hΔ : Δ ≠ 0)
    (hle : |Δ'| ≤ |Δ|) (hg : ∀ g : ℤ, g ∣ aux_sym_10046 → g ∣ Δ → g ∣ 16) :
    ∃ t : ℤ, (t = 1 ∨ t = 16) ∧ aux_sym_10046 = t * h_step_254 ∧ Δ = t ^ 3 * Δ' := by
  have hvs : v * v.den = v.num := Rat.mul_den_eq_num v
  have hr0 : v.num ≠ 0 := Rat.num_ne_zero.mpr aux_sym_6589
  have h_step_23599 : v.num.natAbs.Coprime v.den := v.reduced
  have hcop : IsCoprime v.num (v.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using h_step_23599
  have h1 : h_step_254 * (v.den : ℤ) ^ 4 = v.num ^ 4 * aux_sym_10046 := by
    have : (h_step_254 : ℚ) * (v.den : ℚ) ^ 4 = (v.num : ℚ) ^ 4 * aux_sym_10046 := by
      rw [hc, ← hvs]
      ring
    exact_mod_cast this
  have h2 : Δ' * (v.den : ℤ) ^ 12 = v.num ^ 12 * Δ := by
    have : (Δ' : ℚ) * (v.den : ℚ) ^ 12 = (v.num : ℚ) ^ 12 * Δ := by
      rw [hd, ← hvs]
      ring
    exact_mod_cast this
  have aux_sym_9897 : (v.den : ℤ) ^ 4 ∣ aux_sym_10046 :=
    (hcop.symm.pow (m := 4) (n := 4)).dvd_of_dvd_mul_left ⟨h_step_254, by linear_combination -h1⟩
  have h_step_6155 : (v.den : ℤ) ^ 12 ∣ Δ :=
    (hcop.symm.pow (m := 12) (n := 12)).dvd_of_dvd_mul_left ⟨Δ', by linear_combination -h2⟩
  have aux_sym_4289 : (v.den : ℤ) ^ 4 ∣ Δ := (pow_dvd_pow _ (by norm_num)).trans h_step_6155
  have h_step_17156 : v.den ^ 4 ∣ 16 := by exact_mod_cast hg _ aux_sym_9897 aux_sym_4289
  have aux_sym_4074 : v.den ≤ 2 := by
    have h := Nat.le_of_dvd (by norm_num) h_step_17156
    by_contra hlt
    push Not at hlt
    have : 3 ^ 4 ≤ v.den ^ 4 := Nat.pow_le_pow_left hlt 4
    omega
  have h_step_48108 : 0 < |Δ| := abs_pos.mpr hΔ
  have habs : |Δ'| * (v.den : ℤ) ^ 12 = |v.num| ^ 12 * |Δ| := by
    have := congrArg abs h2
    simpa [abs_mul, abs_pow] using this
  have hrs : |v.num| ≤ v.den := by
    by_contra hlt
    push Not at hlt
    have hp : ((v.den : ℤ)) ^ 12 < |v.num| ^ 12 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    nlinarith [mul_lt_mul_of_pos_right hp h_step_48108,
      mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℤ) ≤ (v.den : ℤ) ^ 12)]
  have hrn : v.num.natAbs ≤ v.den := by
    rw [Int.abs_eq_natAbs] at hrs
    exact_mod_cast hrs
  have hden := v.den_pos
  have hr1 : v.num.natAbs = 1 := by
    have aux_sym_1930 : v.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hr0
    generalize v.num.natAbs = n at aux_sym_1930 hrn h_step_23599
    generalize v.den = s at aux_sym_4074 hrn h_step_23599 hden
    interval_cases s <;> interval_cases n <;> simp_all
  have h_step_45546 : v.num ^ 4 = 1 := by
    rcases Int.natAbs_eq_iff.mp hr1 with h | h <;> rw [h] <;> norm_num
  have h_step_49162 : v.num ^ 12 = 1 := by
    rcases Int.natAbs_eq_iff.mp hr1 with h | h <;> rw [h] <;> norm_num
  refine ⟨(v.den : ℤ) ^ 4, ?_, by linear_combination -h1 - aux_sym_10046 * h_step_45546, ?_⟩
  · generalize v.den = s at aux_sym_4074 hden
    interval_cases s <;> norm_num
  · linear_combination -h2 - Δ * h_step_49162

private lemma le_of_prime_lem_7 (x k : ℤ) (n : ℕ) (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ k → p ≠ 2 → p ∣ n ∧ ¬ (p : ℤ) ∣ x) :
    prodDef_40 x k ≤ 4 * aux_sym_9553 n := by
  have h_step_3470 : 0 < aux_sym_9553 n := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  refine Nat.le_of_dvd (by positivity) ?_
  unfold prodDef_40
  rw [← Finset.prod_filter_mul_prod_filter_not _ (fun p => p = 2)]
  refine mul_dvd_mul ?_ ?_
  · rw [Finset.filter_eq']
    split_ifs
    · rw [Finset.prod_singleton]
      split_ifs <;> norm_num
    · simp
  · have e : ∀ p ∈ k.natAbs.primeFactors.filter (fun p => ¬ p = 2),
        (if (p : ℤ) ∣ x then p ^ 2 else p) = p := by
      intro p hp
      rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
      simp [(h p hp.1.1 (Int.natCast_dvd.mpr hp.1.2.1) hp.2).2]
    rw [Finset.prod_congr rfl e]
    refine Finset.prod_dvd_prod_of_subset _ _ _ ?_
    intro p hp
    rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
    exact Nat.mem_primeFactors.mpr
      ⟨hp.1.1, (h p hp.1.1 (Int.natCast_dvd.mpr hp.1.2.1) hp.2).1, hn⟩

theorem aux_lem_3950 : weierstrassCoprimeDef_2 := by
  intro a b c ha hb hab hc
  subst hc
  have hcop : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  set E := weierstrassDef_35 (a : ℤ) (b : ℤ)
  have h_step_7328 : E.c₄ = 16 * ((a : ℤ) ^ 2 + a * b + b ^ 2) := aux_eq_lem_13228 _ _
  have h_step_24047 : E.Δ = 16 * ((a : ℤ) * b * (a + b)) ^ 2 := aux_eq_lem_2672 _ _
  have hm := aux_lem_12126 (a : ℤ) b hcop
  have h_step_4242 : E.Δ ≠ 0 := by rw [h_step_24047]; positivity
  classical
  have hS : ∃ k : ℕ, ∃ (C : VariableChange ℚ) (W : WeierstrassCurve ℤ),
      W.baseChange ℚ = C • E.baseChange ℚ ∧ W.Δ.natAbs = k :=
    ⟨_, 1, E, (one_smul _ _).symm, rfl⟩
  obtain ⟨C₀, W₀, h_step_44149, hk⟩ := Nat.find_spec hS
  have aux_sym_2099 : ∀ (C : VariableChange ℚ) (W : WeierstrassCurve ℤ),
      W.baseChange ℚ = C • E.baseChange ℚ → W₀.Δ.natAbs ≤ W.Δ.natAbs := fun C W hW =>
    hk ▸ Nat.find_min' hS ⟨C, W, hW, rfl⟩
  have h_step_55112 : |W₀.Δ| ≤ |E.Δ| := by
    have := aux_sym_2099 1 E (one_smul _ _).symm
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast this
  have hc₄ : (W₀.c₄ : ℚ) = ((C₀.u⁻¹ : ℚˣ) : ℚ) ^ 4 * (E.c₄ : ℚ) := by
    have := congrArg WeierstrassCurve.c₄ h_step_44149
    rw [variableChange_c₄] at this
    simpa [baseChange, map_c₄] using this
  have hΔ : (W₀.Δ : ℚ) = ((C₀.u⁻¹ : ℚˣ) : ℚ) ^ 12 * (E.Δ : ℚ) := by
    have := congrArg WeierstrassCurve.Δ h_step_44149
    rw [variableChange_Δ] at this
    simpa [baseChange, map_Δ] using this
  obtain ⟨t, ht, htc, htd⟩ := aux_eq_lem_6530 E.c₄ E.Δ W₀.c₄ W₀.Δ _ (Units.ne_zero _) hc₄ hΔ
    h_step_4242 h_step_55112 fun g h1 h2 => by
      rw [h_step_7328] at h1
      rw [h_step_24047] at h2
      exact aux_lem_1001 hm h1 h2
  have h_step_15174 : W₀.Δ ≠ 0 := by
    rintro h
    rw [h, mul_zero] at htd
    exact h_step_4242 htd
  refine ⟨W₀, h_step_15174, ?_, ?_, ?_⟩
  · intro C W hW
    have h' : W.baseChange ℚ = (C * C₀) • E.baseChange ℚ := by rw [hW, h_step_44149, mul_smul]
    have := aux_sym_2099 _ _ h'
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast this
  · have hq : 0 < (a : ℤ) ^ 2 + a * b + b ^ 2 := by positivity
    have h_step_8279 : (a : ℤ) ^ 2 + a * b + b ^ 2 ≤ |W₀.c₄| := by
      rcases ht with rfl | rfl
      · rw [h_step_7328, one_mul] at htc
        rw [← htc, abs_of_pos (by positivity)]
        linarith
      · rw [h_step_7328] at htc
        have : W₀.c₄ = (a : ℤ) ^ 2 + a * b + b ^ 2 := by linarith
        rw [this, abs_of_pos hq]
    push_cast
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  · refine le_of_prime_lem_7 _ _ _ (by positivity) fun p hp hpd hp2 => ?_
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have h_step_28253 : ¬ (p : ℤ) ∣ 16 := by
      intro h_step_17156
      have h2 : (p : ℤ) ∣ 2 := hpz.dvd_of_dvd_pow (n := 4) (by norm_num at h_step_17156 ⊢; exact h_step_17156)
      have : p ∣ 2 := by exact_mod_cast h2
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    have h_step_43532 : (p : ℤ) ∣ 16 * ((a : ℤ) * b * (a + b)) ^ 2 := by
      rw [← h_step_24047, htd]
      exact dvd_mul_of_dvd_right hpd _
    have hpn : (p : ℤ) ∣ (a : ℤ) * b * (a + b) :=
      hpz.dvd_of_dvd_pow ((hpz.dvd_or_dvd h_step_43532).resolve_left h_step_28253)
    refine ⟨by exact_mod_cast hpn, fun hpx => ?_⟩
    have hpc : (p : ℤ) ∣ 16 * ((a : ℤ) ^ 2 + a * b + b ^ 2) := by
      rw [← h_step_7328, htc]
      exact dvd_mul_of_dvd_right hpx _
    have aux_sym_6094 := (hpz.dvd_or_dvd hpc).resolve_left h_step_28253
    exact hpz.not_isUnit (hm.isUnit_of_dvd' aux_sym_6094 hpn)

end AuxNs3019
