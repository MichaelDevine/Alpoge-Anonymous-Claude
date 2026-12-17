import Proofs.General.AuxLemmas1004
import Proofs.Prime.CoprimeLe

namespace aux_sym_5167.AuxNs404.AuxNs248

open aux_sym_4157 AuxNs3019 IsDedekindDomain NumberField Module Real Rat.HeightOneSpectrum

theorem aux_ne_lem_232 {F : Type} [Field F] [NumberField F] {y : F} (hy : y ≠ 0) :
    {v : HeightOneSpectrum (𝓞 F) | v.valuation F y ≠ 1}.Finite := by
  refine ((HeightOneSpectrum.Support.finite (𝓞 F) y).union
    (HeightOneSpectrum.Support.finite (𝓞 F) y⁻¹)).subset fun v aux_sym_6589 => ?_
  rcases lt_or_gt_of_ne aux_sym_6589 with h | h
  · refine Or.inr ?_
    change 1 < v.valuation F y⁻¹
    rw [map_inv₀]
    exact (one_lt_inv₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 hy))).2 h
  · exact Or.inl h

theorem log_le_lem_274 {x : ℚ} (h0 : x ≠ 0) (h1 : x ≠ 1) :
    log (aux_sym_9553 (x.num * (x.den - x.num) * x.den).natAbs) ≤ finrankIdealLogDef_6 x := by
  classical
  have hS := (aux_ne_lem_232 h0).union (aux_ne_lem_232 (sub_ne_zero.2 h1))
  have hsum : finrankIdealLogDef_6 x = ∑ v ∈ hS.toFinset, log (Ideal.absNorm v.asIdeal) := by
    rw [finrankIdealLogDef_6, finrank_self, Nat.cast_one, div_one]
    exact finsum_mem_eq_finite_toFinset_sum _ hS
  have hsub : (x.num * (x.den - x.num) * x.den).natAbs.primeFactors ⊆ hS.toFinset.image natGenerator := by
    intro p hp
    have hp' := Nat.prime_of_mem_primeFactors hp
    obtain ⟨v, aux_sym_6589⟩ := (primesEquiv (R := 𝓞 ℚ)).surjective ⟨p, hp'⟩
    refine Finset.mem_image.2 ⟨v, hS.mem_toFinset.2 ?_, congrArg Subtype.val aux_sym_6589⟩
    by_contra hc
    have : Fact p.Prime := ⟨hp'⟩
    have he : (v.valuation ℚ).IsEquiv (Rat.padicValuation p) := by
      simpa only [aux_sym_6589] using valuation_equiv_padicValuation v
    have hx : Rat.padicValuation p x = 1 := he.eq_one_iff_eq_one.1 (not_not.1 fun h => hc (Or.inl h))
    have hx1 : Rat.padicValuation p (x - 1) = 1 :=
      he.eq_one_iff_eq_one.1 (not_not.1 fun h => hc (Or.inr h))
    have hd : Rat.padicValuation p (x.den : ℚ) = 1 := by
      rw [Rat.padicValuation_natCast, Int.padicValuation_eq_one_iff, Int.natCast_dvd_natCast]
      exact Rat.padicValuation_le_one_iff.1 hx.le
    have hm : ((x.num * (x.den - x.num) * x.den : ℤ) : ℚ) = -(x * (x - 1) * x.den ^ 3) := by
      push_cast
      rw [← Rat.mul_den_eq_num]
      ring
    refine Int.padicValuation_eq_one_iff.1 ?_ (Int.natCast_dvd.2 (Nat.dvd_of_mem_primeFactors hp))
    rw [← Rat.padicValuation_cast, hm, Valuation.map_neg, map_mul, map_mul, map_pow, hx, hx1, hd]
    simp
  rw [hsum, aux_sym_9553, Nat.cast_prod, log_prod fun p hp =>
    Nat.cast_ne_zero.2 (Nat.prime_of_mem_primeFactors hp).ne_zero]
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => log_natCast_nonneg p).trans
    ((Finset.sum_image_le_of_nonneg fun p _ => log_natCast_nonneg p).trans
      (Finset.sum_le_sum fun v _ => ?_))
  have hN := HeightOneSpectrum.one_lt_absNorm v
  have hdvd : natGenerator v ∣ Ideal.absNorm v.asIdeal := (natGenerator_dvd_iff v).2 (by
    simpa using Ideal.mem_map_of_mem (Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)) (Ideal.absNorm_mem v.asIdeal))
  exact log_le_log (Nat.cast_pos.2 (prime_natGenerator v).pos)
    (Nat.cast_le.2 (Nat.le_of_dvd (by omega) hdvd))

theorem aux_lem_3064 {ε : ℝ} {A : ℕ} (hε : 0 ≤ ε) (h : NaturalInequalityAtInternal ε (2 ^ A : ℕ)) :
    numberFieldDef_207 ℚ (1 + ε) A := by
  intro x h0 h1
  have hn : x.num ≠ 0 := Rat.num_ne_zero.2 h0
  have hd : (x.den : ℤ) ≠ 0 := Nat.cast_ne_zero.2 x.den_nz
  have hnd : (x.den : ℤ) - x.num ≠ 0 := fun e => h1 (by
    rw [← x.num_div_den, ← sub_eq_zero.1 e, Int.cast_natCast, div_self (Nat.cast_ne_zero.2 x.den_nz)])
  have hg : Int.gcd x.num (x.den - x.num) = 1 := by
    rw [Int.gcd_sub_self_right]
    exact x.reduced
  have hb := aux_lem_25427 ε _ h x.num (x.den - x.num) x.den hn hnd hd (by ring)
  simp only [hg, Nat.cast_one, Int.ediv_one, mul_one] at hb
  have hr := log_le_lem_274 h0 h1
  have hR : (0 : ℝ) < aux_sym_9553 (x.num * (x.den - x.num) * x.den).natAbs :=
    Nat.cast_pos.2 (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  have hmax : ((max x.num.natAbs x.den : ℕ) : ℝ) ≤ ((max (max |x.num| |x.den - x.num|) |(x.den : ℤ)| : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.cast_le, Nat.cast_max, Int.natCast_natAbs]
    exact max_le_max (le_max_left _ _) (le_abs_self _)
  have aux_sym_5417 := log_le_log (Nat.cast_pos.2 (lt_max_of_lt_right x.den_pos)) (hmax.trans hb)
  rw [log_mul (by positivity) (by positivity), log_rpow hR, Nat.cast_pow, log_pow] at aux_sym_5417
  have h2 : log ((2 : ℕ) : ℝ) ≤ 1 := by
    have := log_two_lt_d9
    push_cast
    linarith
  rw [ht, finrank_self, Nat.cast_one, div_one, Rat.logHeight₁_eq_log_max]
  nlinarith [mul_le_mul_of_nonneg_left hr (by linarith : 0 ≤ 1 + ε),
    mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg A)]

def auxDef_2559 (k : ℕ) : ℕ := 2 ^ 2 ^ k

theorem aux_lem_16753 {n k : ℕ} (hk : 12 * n + 90 = k) : NaturalInequalityAtInternal (1 / (n + 1)) (2 ^ auxDef_2559 k : ℕ) :=
  hk ▸ aux_sym_5167.aux_lem_13727 n

theorem finrank_le_lem_33 {k l : ℕ} (hk : 8 ≤ k) (hl : k + 11 = l) :
    aux_sym_1300 (finrank ℚ ℚ) |(discr ℚ : ℝ)| (1 + 1 / (((5 : ℕ) : ℝ) + 1)) (auxDef_2559 k) ≤ auxDef_2559 l := by
  have h1 : 2 ^ 2 ^ 8 ≤ auxDef_2559 k := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos hk)
  have h2 : auxDef_2559 k ^ (1920 * 1) ≤ auxDef_2559 l := by
    unfold auxDef_2559
    rw [← hl, ← pow_mul, pow_add]
    exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left _ (by norm_num))
  have hA : ((2 : ℝ) ^ 2 ^ 8) ≤ auxDef_2559 k := by exact_mod_cast h1
  have h3 := log_le_lem_44 (d := 1) (A := auxDef_2559 k) (D := 1) le_rfl
    (le_trans (by norm_num) hA) (le_trans (by norm_num) hA)
  rw [log_one, add_zero, mul_one] at h3
  rw [finrank_self, discr_rat, Int.cast_one, abs_one,
    show (1 + 1 / (((5 : ℕ) : ℝ) + 1)) = 7 / 6 by norm_num]
  exact h3.trans (by exact_mod_cast h2)

theorem weierstrass_prime_ne_zero_lem_2 {k l : ℕ} (hk : 12 * 5 + 90 = k) (hl : k + 11 = l) :
    weierstrassPrimeDef_52 (2 ^ 2 ^ l) ∧ ∀ (W₁ W₂ : WeierstrassCurve ℚ) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 →
      p.Prime → 2 ^ 2 ^ l < p → auxDef_14281 W₁ W₂ p → weierstrassPolyAevalDef_2 W₁ W₂ := by
  have habc := aux_lem_3064 (by positivity) (aux_lem_16753 hk)
  have hle := finrank_le_lem_33 (k := k) (by omega) hl
  refine ⟨fun W p hΔ h_step_35176 hp hB => ?_, fun W₁ W₂ p h₁ h₂ hp hB hC =>
    aux_lem_10121 ℚ _ _ (by norm_num) (by norm_num) (Nat.cast_nonneg _) habc W₁ W₂ p h₁ h₂ hp
      (hle.trans_lt (Nat.cast_lt.2 hB)) hC⟩
  have h_step_41701 : 2 ^ 2 ^ 3 ≤ 2 ^ 2 ^ l := Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right two_pos (by omega))
  refine aux_lem_4414 ℚ W p hΔ hp (le_trans (by norm_num) (h_step_41701.trans hB.le)) (fun h => ?_)
    (aux_lem_23879 ℚ _ _ (by norm_num) (by norm_num) (Nat.cast_nonneg _) habc W
      (Rat.castHom ℂ) p hΔ (h_step_35176 _) hp (hle.trans_lt (Nat.cast_lt.2 hB)))
  rw [discr_rat] at h
  exact hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)

theorem aux_lem_8524 : weierstrassPrimeDef_52 (2 ^ 2 ^ 161) :=
  (weierstrass_prime_ne_zero_lem_2 (k := 150) (l := 161) (by norm_num) (by norm_num)).1

theorem weierstrass_prime_ne_zero_lem : ∀ (W₁ W₂ : WeierstrassCurve ℚ) (p : ℕ), W₁.Δ ≠ 0 → W₂.Δ ≠ 0 →
    p.Prime → 2 ^ 2 ^ 161 < p → auxDef_14281 W₁ W₂ p → weierstrassPolyAevalDef_2 W₁ W₂ :=
  (weierstrass_prime_ne_zero_lem_2 (k := 150) (l := 161) (by norm_num) (by norm_num)).2

end aux_sym_5167.AuxNs404.AuxNs248
