module
public import Proofs.CoreArithmetic.AnalyticZeroFreePrimeSumLe

@[expose] public section

open scoped BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34.CombinatoricsGraphNs464

open AnalyticZeroFree

theorem log_prime_abs_le_lem_4 (A : Finset Nat.Primes) {d : ℤ} (hd : d ≠ 0) :
    ∑ P ∈ A.filter (fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ d), Real.log (P : ℕ) ≤ Real.log |(d : ℝ)| := by
  classical
  set B := A.filter (fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ d)
  have hn : d.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hd
  have hsub : B.map ⟨fun P : Nat.Primes => (P : ℕ), Nat.Primes.coe_nat_injective⟩ ⊆ d.natAbs.primeFactors := by
    intro p hp
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk] at hp
    obtain ⟨P, hP, rfl⟩ := hp
    have h_eq_hyp_4996 : ((P : ℕ) : ℤ) ∣ d := (Finset.mem_filter.mp hP).2
    exact Nat.mem_primeFactors.mpr ⟨P.2, Int.natCast_dvd.mp h_eq_hyp_4996, hn⟩
  have h1 : ∑ P ∈ B, Real.log (P : ℕ) ≤ ∑ p ∈ d.natAbs.primeFactors, Real.log p := by
    have e : ∑ p ∈ B.map ⟨fun P : Nat.Primes => (P : ℕ), Nat.Primes.coe_nat_injective⟩, Real.log (p : ℝ)
        = ∑ P ∈ B, Real.log ((P : ℕ) : ℝ) := Finset.sum_map _ _ _
    rw [← e]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => Real.log_natCast_nonneg p
  have h2 : ∑ p ∈ d.natAbs.primeFactors, Real.log p = Real.log ((∏ p ∈ d.natAbs.primeFactors, p : ℕ) : ℝ) := by
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero
  have h3 : ((∏ p ∈ d.natAbs.primeFactors, p : ℕ) : ℝ) ≤ |(d : ℝ)| := by
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd d.natAbs)
    have habs : ((d.natAbs : ℕ) : ℝ) = |(d : ℝ)| := by
      rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
    rw [← habs]; exact_mod_cast hle
  have hpos : (0 : ℝ) < ((∏ p ∈ d.natAbs.primeFactors, p : ℕ) : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero)
  calc ∑ P ∈ B, Real.log (P : ℕ) ≤ _ := h1
    _ = _ := h2
    _ ≤ Real.log |(d : ℝ)| := Real.log_le_log hpos h3

theorem inj_zmod_ne_of_log_lem_2 (ω : ConvexMeasureNs10) (c₁ : ℕ) {T H : ℝ} {k : ℕ} (ν : Fin k → ℤ) (hinj : Function.Injective ν)
    (s : ℤ) (hs : ∀ u, s ≠ ν u) (hT : 100 ≤ T) (hk : (k : ℝ) ≤ T ^ ((1 : ℝ) / 100)) (hH : 1 ≤ H)
    (h_log_hyp_368 : Real.log H ≤ T ^ ((1 : ℝ) / 100)) (hν : ∀ u, (|ν u| : ℝ) ≤ H) (h_exp_le_hyp_142 : (|s| : ℝ) ≤ H)
    (hΛ : T ^ (c₁ + 2) ≤ ω.Λ) :
    ω.ConvexMeasureNs2124 (T ^ c₁)⁻¹ fun P => Function.Injective (fun v => (ν v : ZMod P)) ∧
      ∀ v, (ν v : ZMod P) ≠ (s : ZMod P) := by
  classical
  set absDef_100 : Finset (Fin k × Fin k) := Finset.univ.filter (fun p => p.1 ≠ p.2) with h_sum_hyp_72
  set f : Nat.Primes → ℝ := fun P =>
    (∑ p ∈ absDef_100, if ((P : ℕ) : ℤ) ∣ ν p.1 - ν p.2 then (1 : ℝ) else 0) +
      ∑ u : Fin k, if ((P : ℕ) : ℤ) ∣ s - ν u then (1 : ℝ) else 0 with hf
  have core_arithmetic_eq_zero_lem_46 : ∀ P, 0 ≤ f P := fun P => by
    simp only [hf]
    exact add_nonneg (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
      (Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num)
  have h_log_hyp_270 : 0 ≤ Real.log (2 * H) := Real.log_nonneg (by linarith)
  have hdiff : ∀ d : ℤ, d ≠ 0 → |(d : ℝ)| ≤ 2 * H →
      ∑ P ∈ ω.S, (if ((P : ℕ) : ℤ) ∣ d then (1 : ℝ) else 0) * Real.log (P : ℕ) ≤ Real.log (2 * H) := by
    intro d hd h_le_hyp_11054
    have hd' : (0 : ℝ) < |(d : ℝ)| := abs_pos.mpr (by exact_mod_cast hd)
    calc ∑ P ∈ ω.S, (if ((P : ℕ) : ℤ) ∣ d then (1 : ℝ) else 0) * Real.log (P : ℕ)
        = ∑ P ∈ ω.S.filter (fun P : Nat.Primes => ((P : ℕ) : ℤ) ∣ d), Real.log (P : ℕ) := by
          rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun P _ => by split_ifs <;> simp
      _ ≤ Real.log |(d : ℝ)| := log_prime_abs_le_lem_4 ω.S hd
      _ ≤ Real.log (2 * H) := Real.log_le_log hd' h_le_hyp_11054
  have hνs : ∀ u v, |((ν u - ν v : ℤ) : ℝ)| ≤ 2 * H := fun u v => by
    push_cast
    have := abs_sub (ν u : ℝ) (ν v); have := hν u; have := hν v; linarith
  have h_sum_hyp_34 : ∀ u, |((s - ν u : ℤ) : ℝ)| ≤ 2 * H := fun u => by
    push_cast
    have := abs_sub (s : ℝ) (ν u); have := hν u; linarith
  have hB : ∑ P ∈ ω.S, f P * Real.log (P : ℕ) ≤ ((k : ℝ) ^ 2 + k) * Real.log (2 * H) := by
    simp only [hf, add_mul, Finset.sum_add_distrib, Finset.sum_mul]
    rw [Finset.sum_comm (s := ω.S) (t := absDef_100), Finset.sum_comm (s := ω.S) (t := Finset.univ)]
    have hpc : (absDef_100.card : ℝ) ≤ (k : ℝ) ^ 2 := by
      have : absDef_100.card ≤ k * k := by
        calc absDef_100.card ≤ (Finset.univ : Finset (Fin k × Fin k)).card := Finset.card_filter_le _ _
          _ = k * k := by simp
      rw [sq]; exact_mod_cast this
    have e1 : ∑ p ∈ absDef_100, ∑ P ∈ ω.S, (if ((P : ℕ) : ℤ) ∣ ν p.1 - ν p.2 then (1 : ℝ) else 0) * Real.log (P : ℕ)
        ≤ (k : ℝ) ^ 2 * Real.log (2 * H) := by
      calc _ ≤ ∑ _p ∈ absDef_100, Real.log (2 * H) := Finset.sum_le_sum fun p hp => by
            refine hdiff _ ?_ (hνs _ _)
            have coeff_ne_zero_of_val_lem : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
            exact sub_ne_zero.mpr (hinj.ne coeff_ne_zero_of_val_lem)
        _ = absDef_100.card * Real.log (2 * H) := by simp
        _ ≤ _ := mul_le_mul_of_nonneg_right hpc h_log_hyp_270
    have e2 : ∑ u : Fin k, ∑ P ∈ ω.S, (if ((P : ℕ) : ℤ) ∣ s - ν u then (1 : ℝ) else 0) * Real.log (P : ℕ)
        ≤ (k : ℝ) * Real.log (2 * H) := by
      calc _ ≤ ∑ _u : Fin k, Real.log (2 * H) :=
            Finset.sum_le_sum fun u _ => hdiff _ (sub_ne_zero.mpr (hs u)) (h_sum_hyp_34 u)
        _ = _ := by simp
    linarith
  have hM := ω.core_arithmetic_lt_of_log_prime_lem f core_arithmetic_eq_zero_lem_46 one_pos hB
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono ω hM ?_ ?_
  ·
    set t : ℝ := T ^ ((1 : ℝ) / 100) with ht
    have val_fld_2864 : (0 : ℝ) < T := by linarith
    have core_arithmetic_eq_lem_1284 : 1 ≤ t := Real.one_le_rpow (by linarith) (by norm_num)
    have h_le_hyp_4366 : t ^ (100 : ℕ) = T := by
      rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]; norm_num
    have polynomial_rings_le_lem_24 : t ^ (3 : ℕ) ≤ T := by
      rw [← h_le_hyp_4366]; exact pow_le_pow_right₀ core_arithmetic_eq_lem_1284 (by norm_num)
    have h_log_eq_hyp_6 : Real.log 2 ≤ 1 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num); linarith
    have hlH : Real.log (2 * H) ≤ 2 * t := by
      rw [Real.log_mul (by norm_num) (by linarith)]; linarith
    have core_arithmetic_exists_lem_758 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h_le_hyp_916 : (k : ℝ) ^ 2 + k ≤ 2 * t ^ 2 := by nlinarith
    have h_eq_hyp_8844 : ((k : ℝ) ^ 2 + k) * Real.log (2 * H) ≤ T ^ 2 := by
      calc ((k : ℝ) ^ 2 + k) * Real.log (2 * H) ≤ (2 * t ^ 2) * (2 * t) :=
            mul_le_mul h_le_hyp_916 hlH h_log_hyp_270 (by positivity)
        _ = 4 * t ^ (3 : ℕ) := by ring
        _ ≤ 4 * T := by linarith
        _ ≤ T ^ 2 := by nlinarith
    have h_mem_hyp_1064 : (0 : ℝ) < T ^ c₁ := pow_pos val_fld_2864 _
    rw [one_mul, div_le_iff₀ ω.val_fld_550]
    calc ((k : ℝ) ^ 2 + k) * Real.log (2 * H) ≤ T ^ 2 := h_eq_hyp_8844
      _ = (T ^ c₁)⁻¹ * T ^ (c₁ + 2) := by rw [pow_add]; field_simp
      _ ≤ (T ^ c₁)⁻¹ * ω.Λ := mul_le_mul_of_nonneg_left hΛ (inv_nonneg.mpr h_mem_hyp_1064.le)
  ·
    intro P _ hP
    have h_step_hyp_44948 : ∀ p ∈ absDef_100, ¬ ((P : ℕ) : ℤ) ∣ ν p.1 - ν p.2 := by
      intro p hp h_step_hyp_42908
      have h1 : (1 : ℝ) ≤ ∑ p ∈ absDef_100, if ((P : ℕ) : ℤ) ∣ ν p.1 - ν p.2 then (1 : ℝ) else 0 := by
        have := Finset.single_le_sum (f := fun p : Fin k × Fin k => if ((P : ℕ) : ℤ) ∣ ν p.1 - ν p.2 then (1 : ℝ) else 0)
          (fun q _ => ite_nonneg zero_le_one le_rfl) hp
        simpa [h_step_hyp_42908] using this
      have h2 : (0 : ℝ) ≤ ∑ u : Fin k, if ((P : ℕ) : ℤ) ∣ s - ν u then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have : f P < 1 := hP
      simp only [hf] at this
      linarith
    have h_eq_hyp_1790 : ∀ u, ¬ ((P : ℕ) : ℤ) ∣ s - ν u := by
      intro u h_step_hyp_42908
      have h1 : (1 : ℝ) ≤ ∑ u : Fin k, if ((P : ℕ) : ℤ) ∣ s - ν u then (1 : ℝ) else 0 := by
        have := Finset.single_le_sum (f := fun u : Fin k => if ((P : ℕ) : ℤ) ∣ s - ν u then (1 : ℝ) else 0)
          (fun q _ => ite_nonneg zero_le_one le_rfl) (Finset.mem_univ u)
        simpa [h_step_hyp_42908] using this
      have h2 : (0 : ℝ) ≤ ∑ p ∈ absDef_100, if ((P : ℕ) : ℤ) ∣ ν p.1 - ν p.2 then (1 : ℝ) else 0 :=
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      have : f P < 1 := hP
      simp only [hf] at this
      linarith
    refine ⟨fun u v huv => ?_, fun v core_arithmetic_eq_lem_15176 => ?_⟩
    · by_contra coeff_ne_zero_of_val_lem
      have h_step_hyp_42908 : ((P : ℕ) : ℤ) ∣ ν v - ν u := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp huv
      exact h_step_hyp_44948 (u, v) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, coeff_ne_zero_of_val_lem⟩) (by
        have := dvd_neg.mpr h_step_hyp_42908; simpa using this)
    · exact h_eq_hyp_1790 v ((ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp core_arithmetic_eq_lem_15176)

end ArtinDedekindLSeries.PolynomialRingsNs34.CombinatoricsGraphNs464
