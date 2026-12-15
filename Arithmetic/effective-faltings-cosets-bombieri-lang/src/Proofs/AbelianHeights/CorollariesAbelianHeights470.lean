module
public import Proofs.AbelianHeights.CorollariesNumberFieldTwoCubic

public section

namespace Corollaries

open AbcStatement WeierstrassCurve

private def abelianHeightsDef_470 (a b : ℤ) : WeierstrassCurve ℤ := ⟨0, b - a, 0, -(a * b), 0⟩

private lemma abelian_heights_eq_lem_2554 (a b : ℤ) :
    (abelianHeightsDef_470 a b).c₄ = 16 * (a ^ 2 + a * b + b ^ 2) := by
  simp only [abelianHeightsDef_470, c₄, b₂, b₄]
  ring

private lemma abelian_heights_eq_lem_482 (a b : ℤ) :
    (abelianHeightsDef_470 a b).Δ = 16 * (a * b * (a + b)) ^ 2 := by
  simp only [abelianHeightsDef_470, Δ, b₂, b₄, b₆, b₈]
  ring

private lemma coprime_prop_lem_14 (a b : ℤ) (h : IsCoprime a b) :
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

private lemma abelian_heights_dvd_of_coprime_lem {m n g : ℤ} (h : IsCoprime m n) (h1 : g ∣ 16 * m)
    (h2 : g ∣ 16 * n ^ 2) : g ∣ 16 := by
  obtain ⟨u, w, huw⟩ := h.pow_right (n := 2)
  have e : (16 : ℤ) = u * (16 * m) + w * (16 * n ^ 2) := by linear_combination -16 * huw
  rw [e]
  exact dvd_add (dvd_mul_of_dvd_right h1 u) (dvd_mul_of_dvd_right h2 w)

private lemma abelian_heights_eq_of_abs_lem (combinatoricsGraphDef_634 Δ h_step_hyp_322 Δ' : ℤ) (v : ℚ) (core_arithmetic_eq_lem_15176 : v ≠ 0)
    (hc : (h_step_hyp_322 : ℚ) = v ^ 4 * combinatoricsGraphDef_634) (hd : (Δ' : ℚ) = v ^ 12 * Δ) (hΔ : Δ ≠ 0)
    (hle : |Δ'| ≤ |Δ|) (hg : ∀ g : ℤ, g ∣ combinatoricsGraphDef_634 → g ∣ Δ → g ∣ 16) :
    ∃ t : ℤ, (t = 1 ∨ t = 16) ∧ combinatoricsGraphDef_634 = t * h_step_hyp_322 ∧ Δ = t ^ 3 * Δ' := by
  have hvs : v * v.den = v.num := Rat.mul_den_eq_num v
  have hr0 : v.num ≠ 0 := Rat.num_ne_zero.mpr core_arithmetic_eq_lem_15176
  have h_step_hyp_26672 : v.num.natAbs.Coprime v.den := v.reduced
  have hcop : IsCoprime v.num (v.den : ℤ) := by
    rw [Int.isCoprime_iff_gcd_eq_one]
    simpa [Int.gcd] using h_step_hyp_26672
  have h1 : h_step_hyp_322 * (v.den : ℤ) ^ 4 = v.num ^ 4 * combinatoricsGraphDef_634 := by
    have : (h_step_hyp_322 : ℚ) * (v.den : ℚ) ^ 4 = (v.num : ℚ) ^ 4 * combinatoricsGraphDef_634 := by
      rw [hc, ← hvs]
      ring
    exact_mod_cast this
  have h2 : Δ' * (v.den : ℤ) ^ 12 = v.num ^ 12 * Δ := by
    have : (Δ' : ℚ) * (v.den : ℚ) ^ 12 = (v.num : ℚ) ^ 12 * Δ := by
      rw [hd, ← hvs]
      ring
    exact_mod_cast this
  have mvpoly_poly_supp_mem_lem_114 : (v.den : ℤ) ^ 4 ∣ combinatoricsGraphDef_634 :=
    (hcop.symm.pow (m := 4) (n := 4)).dvd_of_dvd_mul_left ⟨h_step_hyp_322, by linear_combination -h1⟩
  have h_dvd_hyp_26 : (v.den : ℤ) ^ 12 ∣ Δ :=
    (hcop.symm.pow (m := 12) (n := 12)).dvd_of_dvd_mul_left ⟨Δ', by linear_combination -h2⟩
  have artin_galois_eq_lem_3870 : (v.den : ℤ) ^ 4 ∣ Δ := (pow_dvd_pow _ (by norm_num)).trans h_dvd_hyp_26
  have h_norm_lt_hyp_22 : v.den ^ 4 ∣ 16 := by exact_mod_cast hg _ mvpoly_poly_supp_mem_lem_114 artin_galois_eq_lem_3870
  have det_eq_lem_132 : v.den ≤ 2 := by
    have h := Nat.le_of_dvd (by norm_num) h_norm_lt_hyp_22
    by_contra hlt
    push Not at hlt
    have : 3 ^ 4 ≤ v.den ^ 4 := Nat.pow_le_pow_left hlt 4
    omega
  have h_lt_hyp_2000 : 0 < |Δ| := abs_pos.mpr hΔ
  have habs : |Δ'| * (v.den : ℤ) ^ 12 = |v.num| ^ 12 * |Δ| := by
    have := congrArg abs h2
    simpa [abs_mul, abs_pow] using this
  have hrs : |v.num| ≤ v.den := by
    by_contra hlt
    push Not at hlt
    have hp : ((v.den : ℤ)) ^ 12 < |v.num| ^ 12 :=
      pow_lt_pow_left₀ hlt (by positivity) (by norm_num)
    nlinarith [mul_lt_mul_of_pos_right hp h_lt_hyp_2000,
      mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℤ) ≤ (v.den : ℤ) ^ 12)]
  have hrn : v.num.natAbs ≤ v.den := by
    rw [Int.abs_eq_natAbs] at hrs
    exact_mod_cast hrs
  have hden := v.den_pos
  have hr1 : v.num.natAbs = 1 := by
    have core_arithmetic_le_lem_1142 : v.num.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hr0
    generalize v.num.natAbs = n at core_arithmetic_le_lem_1142 hrn h_step_hyp_26672
    generalize v.den = s at det_eq_lem_132 hrn h_step_hyp_26672 hden
    interval_cases s <;> interval_cases n <;> simp_all
  have h_step_hyp_51420 : v.num ^ 4 = 1 := by
    rcases Int.natAbs_eq_iff.mp hr1 with h | h <;> rw [h] <;> norm_num
  have h_step_hyp_55524 : v.num ^ 12 = 1 := by
    rcases Int.natAbs_eq_iff.mp hr1 with h | h <;> rw [h] <;> norm_num
  refine ⟨(v.den : ℤ) ^ 4, ?_, by linear_combination -h1 - combinatoricsGraphDef_634 * h_step_hyp_51420, ?_⟩
  · generalize v.den = s at det_eq_lem_132 hden
    interval_cases s <;> norm_num
  · linear_combination -h2 - Δ * h_step_hyp_55524

private lemma abelian_heights_le_of_prime_lem_2 (x k : ℤ) (n : ℕ) (hn : n ≠ 0)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ k → p ≠ 2 → p ∣ n ∧ ¬ (p : ℤ) ∣ x) :
    prodDef_90 x k ≤ 4 * naturalRadical n := by
  have h_integral_hyp_2 : 0 < naturalRadical n := Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos
  refine Nat.le_of_dvd (by positivity) ?_
  unfold prodDef_90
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

theorem coprime_eq_lem_4 : IsCoprimeAbsExistsPred8 := by
  intro a b c ha hb hab hc
  subst hc
  have hcop : IsCoprime (a : ℤ) (b : ℤ) := Nat.isCoprime_iff_coprime.mpr hab
  set E := abelianHeightsDef_470 (a : ℤ) (b : ℤ)
  have h_closed_hyp_24 : E.c₄ = 16 * ((a : ℤ) ^ 2 + a * b + b ^ 2) := abelian_heights_eq_lem_2554 _ _
  have h_tot_deg_le_hyp_34 : E.Δ = 16 * ((a : ℤ) * b * (a + b)) ^ 2 := abelian_heights_eq_lem_482 _ _
  have hm := coprime_prop_lem_14 (a : ℤ) b hcop
  have h_ne_zero_hyp_134 : E.Δ ≠ 0 := by rw [h_tot_deg_le_hyp_34]; positivity
  classical
  have hS : ∃ k : ℕ, ∃ (C : VariableChange ℚ) (W : WeierstrassCurve ℤ),
      W.baseChange ℚ = C • E.baseChange ℚ ∧ W.Δ.natAbs = k :=
    ⟨_, 1, E, (one_smul _ _).symm, rfl⟩
  obtain ⟨C₀, W₀, h_step_hyp_49882, hk⟩ := Nat.find_spec hS
  have artin_galois_exists_of_submodule_matrix_lem : ∀ (C : VariableChange ℚ) (W : WeierstrassCurve ℤ),
      W.baseChange ℚ = C • E.baseChange ℚ → W₀.Δ.natAbs ≤ W.Δ.natAbs := fun C W hW =>
    hk ▸ Nat.find_min' hS ⟨C, W, hW, rfl⟩
  have h_abs_le_hyp_250 : |W₀.Δ| ≤ |E.Δ| := by
    have := artin_galois_exists_of_submodule_matrix_lem 1 E (one_smul _ _).symm
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast this
  have hc₄ : (W₀.c₄ : ℚ) = ((C₀.u⁻¹ : ℚˣ) : ℚ) ^ 4 * (E.c₄ : ℚ) := by
    have := congrArg WeierstrassCurve.c₄ h_step_hyp_49882
    rw [variableChange_c₄] at this
    simpa [baseChange, map_c₄] using this
  have hΔ : (W₀.Δ : ℚ) = ((C₀.u⁻¹ : ℚˣ) : ℚ) ^ 12 * (E.Δ : ℚ) := by
    have := congrArg WeierstrassCurve.Δ h_step_hyp_49882
    rw [variableChange_Δ] at this
    simpa [baseChange, map_Δ] using this
  obtain ⟨t, ht, htc, htd⟩ := abelian_heights_eq_of_abs_lem E.c₄ E.Δ W₀.c₄ W₀.Δ _ (Units.ne_zero _) hc₄ hΔ
    h_ne_zero_hyp_134 h_abs_le_hyp_250 fun g h1 h2 => by
      rw [h_closed_hyp_24] at h1
      rw [h_tot_deg_le_hyp_34] at h2
      exact abelian_heights_dvd_of_coprime_lem hm h1 h2
  have h_ne_zero_hyp_524 : W₀.Δ ≠ 0 := by
    rintro h
    rw [h, mul_zero] at htd
    exact h_ne_zero_hyp_134 htd
  refine ⟨W₀, h_ne_zero_hyp_524, ?_, ?_, ?_⟩
  · intro C W hW
    have h' : W.baseChange ℚ = (C * C₀) • E.baseChange ℚ := by rw [hW, h_step_hyp_49882, mul_smul]
    have := artin_galois_exists_of_submodule_matrix_lem _ _ h'
    rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    exact_mod_cast this
  · have hq : 0 < (a : ℤ) ^ 2 + a * b + b ^ 2 := by positivity
    have h_eq_hyp_1426 : (a : ℤ) ^ 2 + a * b + b ^ 2 ≤ |W₀.c₄| := by
      rcases ht with rfl | rfl
      · rw [h_closed_hyp_24, one_mul] at htc
        rw [← htc, abs_of_pos (by positivity)]
        linarith
      · rw [h_closed_hyp_24] at htc
        have : W₀.c₄ = (a : ℤ) ^ 2 + a * b + b ^ 2 := by linarith
        rw [this, abs_of_pos hq]
    push_cast
    nlinarith [sq_nonneg ((a : ℤ) - b)]
  · refine abelian_heights_le_of_prime_lem_2 _ _ _ (by positivity) fun p hp hpd hp2 => ?_
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have h_not_hyp_122 : ¬ (p : ℤ) ∣ 16 := by
      intro h_norm_lt_hyp_22
      have h2 : (p : ℤ) ∣ 2 := hpz.dvd_of_dvd_pow (n := 4) (by norm_num at h_norm_lt_hyp_22 ⊢; exact h_norm_lt_hyp_22)
      have : p ∣ 2 := by exact_mod_cast h2
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)
    have h_step_hyp_49208 : (p : ℤ) ∣ 16 * ((a : ℤ) * b * (a + b)) ^ 2 := by
      rw [← h_tot_deg_le_hyp_34, htd]
      exact dvd_mul_of_dvd_right hpd _
    have hpn : (p : ℤ) ∣ (a : ℤ) * b * (a + b) :=
      hpz.dvd_of_dvd_pow ((hpz.dvd_or_dvd h_step_hyp_49208).resolve_left h_not_hyp_122)
    refine ⟨by exact_mod_cast hpn, fun hpx => ?_⟩
    have hpc : (p : ℤ) ∣ 16 * ((a : ℤ) ^ 2 + a * b + b ^ 2) := by
      rw [← h_closed_hyp_24, htc]
      exact dvd_mul_of_dvd_right hpx _
    have matrix_linear_eq_lem_7668 := (hpz.dvd_or_dvd hpc).resolve_left h_not_hyp_122
    exact hpz.not_isUnit (hm.isUnit_of_dvd' matrix_linear_eq_lem_7668 hpn)

end Corollaries
