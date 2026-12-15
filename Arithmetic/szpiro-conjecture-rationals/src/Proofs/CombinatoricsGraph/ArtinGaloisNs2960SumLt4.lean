module
public import Proofs.ArtinGalois.ArtinGaloisNs2960GaloisCardStruct

@[expose] public section

noncomputable section
namespace Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
open Arithmetic2.WittSubspaceWeightNs10.Core NumberField IsDedekindDomain

section
variable {L : Type} [Field L] [NumberField L]

private theorem sum_lt_lem_4 (σ : L ≃ₐ[ℚ] L) (u : Fin 3) (y : L) : σ (linearRecurrenceDef_50 u y) = linearRecurrenceDef_50 u (σ y) := by
  fin_cases u <;> simp [linearRecurrenceDef_50]

theorem combinatorics_graph_eq_lem_1236 {γ h : L ≃ₐ[ℚ] L} {y : L} (hγ : γ y = y) (hh : h ∈ Subgroup.zpowers γ) :
    h y = y := by
  have hs : γ ∈ MulAction.stabilizer (L ≃ₐ[ℚ] L) y := MulAction.mem_stabilizer_iff.mpr hγ
  exact MulAction.mem_stabilizer_iff.mp ((Subgroup.zpowers_le.mpr hs) hh)

theorem sum_mem_lem_2120 {M : Type} [AddCommGroup M] (g : ℕ → M) (n : ℕ) (h : g n = g 0) :
    ∑ j ∈ Finset.range n, g (j + 1) = ∑ j ∈ Finset.range n, g j := by
  have h1 := Finset.sum_range_succ' g n
  have h2 := Finset.sum_range_succ g n
  rw [h] at h2
  exact add_right_cancel (h1.symm.trans h2)

theorem sum_mem_lem_1302 {d : ℕ} (ζ : L) (x : Fin d → L) (π : Equiv.Perm (Fin d)) (u : Fin 3) (i : Fin d)
    (k : Fin d.factorial) : (artinGaloisDef_1470 π u i k).ArtinGaloisStruct12 ζ x =
      ∑ j ∈ Finset.range d.factorial, ζ ^ (j * (k : ℕ)) * linearRecurrenceDef_50 u (x ((π ^ j) i)) := by
  simp [artinGaloisDef_1470, LinearRecurrenceSymbolsNs.ArtinGaloisStruct12]

theorem combinatorics_graph_eq_lem_1682 {d : ℕ} {ζ : L} {x : Fin d → L} {γ : L ≃ₐ[ℚ] L} {π : Equiv.Perm (Fin d)}
    (u : Fin 3) (i : Fin d) (k : Fin d.factorial) (hζ : IsPrimitiveRoot ζ d.factorial) (hact : IsCoreArithmeticPropPred12 ζ x γ π) :
    ζ ^ (k : ℕ) * γ ((artinGaloisDef_1470 π u i k).ArtinGaloisStruct12 ζ x) = (artinGaloisDef_1470 π u i k).ArtinGaloisStruct12 ζ x := by
  have hπ : π ^ d.factorial = 1 := by
    have := pow_card_eq_one (x := π)
    rwa [Fintype.card_perm, Fintype.card_fin] at this
  have h3 : (fun j : ℕ => ζ ^ (j * (k : ℕ)) * linearRecurrenceDef_50 u (x ((π ^ j) i))) d.factorial =
      (fun j : ℕ => ζ ^ (j * (k : ℕ)) * linearRecurrenceDef_50 u (x ((π ^ j) i))) 0 := by
    simp [pow_mul, hζ.pow_eq_one, hπ]
  rw [sum_mem_lem_1302, map_sum, Finset.mul_sum]
  refine Eq.trans ?_ (sum_mem_lem_2120 _ _ h3)
  refine Finset.sum_congr rfl fun j _ => ?_
  beta_reduce
  rw [map_mul, map_pow, hact.1, sum_lt_lem_4, hact.2, pow_succ' π j, Equiv.Perm.mul_apply,
    show (j + 1) * (k : ℕ) = k + j * k by ring, pow_add, mul_assoc]

theorem val_eq_lem_468 (w : CoreArithmeticInjNs2 L) {ζ : L} {n : ℕ} (hn : n ≠ 0) (h : ζ ^ n = 1) :
    w.valuation L ζ = 1 := by
  have : w.valuation L ζ ^ n = 1 := by rw [← map_pow, h, map_one]
  exact (pow_eq_one_iff.mp this).resolve_right hn

theorem ideal_val_iff_lem (w : CoreArithmeticInjNs2 L) (m : ℕ) :
    w.valuation L (m : L) < 1 ↔ (m : 𝓞 L) ∈ w.asIdeal := by
  rw [← map_natCast (algebraMap (𝓞 L) L) m, w.valuation_lt_one_iff_mem]

theorem val_lt_of_coprime_lem (w : CoreArithmeticInjNs2 L) {q m : ℕ} (hq : Over w q) (hm : Nat.Coprime q m) :
    ¬ w.valuation L (m : L) < 1 := by
  intro h
  have hm' : (m : 𝓞 L) ∈ w.asIdeal := (ideal_val_iff_lem w m).mp h
  obtain ⟨a, b, hab⟩ := Nat.isCoprime_iff_coprime.mpr hm
  have h1 : (1 : 𝓞 L) ∈ w.asIdeal := by
    have := congrArg (Int.cast : ℤ → 𝓞 L) hab
    push_cast at this
    rw [← this]
    exact w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hq.2) (w.asIdeal.mul_mem_left _ hm')
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

theorem val_eq_lem_380 (w : CoreArithmeticInjNs2 L) {q N : ℕ} (hq : Over w q) (hN : Nat.Coprime q N) (val_fld_4070 : N ≠ 0)
    {ω : L} (hω : ω ^ N = 1) (h_eq_hyp_6882 : ω ≠ 1) : w.valuation L (1 - ω) = 1 := by
  have core_arithmetic_eq_lem_15176 : w.valuation L ω = 1 := val_eq_lem_468 w val_fld_4070 hω
  have hle : w.valuation L (1 - ω) ≤ 1 :=
    ((w.valuation L).map_sub 1 ω).trans (max_le (by rw [map_one]) core_arithmetic_eq_lem_15176.le)
  by_contra coeff_ne_zero_of_val_lem
  have hlt := lt_of_le_of_ne hle coeff_ne_zero_of_val_lem
  apply val_lt_of_coprime_lem w hq hN
  have hsum : (N : L) = ∑ j ∈ Finset.range N, (1 - ω ^ j) := by
    rw [Finset.sum_sub_distrib, geom_sum_eq h_eq_hyp_6882, hω, sub_self, zero_div, sub_zero]
    simp
  rw [hsum]
  refine (w.valuation L).map_sum_lt one_ne_zero fun j _ => ?_
  have hfac : 1 - ω ^ j = (1 - ω) * ∑ t ∈ Finset.range j, ω ^ t := by
    linear_combination mul_geom_sum ω j
  have hs : w.valuation L (∑ t ∈ Finset.range j, ω ^ t) ≤ 1 :=
    (w.valuation L).map_sum_le fun t _ => by rw [map_pow, core_arithmetic_eq_lem_15176, one_pow]
  rw [hfac, map_mul]
  exact mul_lt_one_of_lt_of_le hlt hs

theorem val_lt_lem_2 {w : CoreArithmeticInjNs2 L} {y : L} (hy : y ≠ 0) (core_arithmetic_eq_lem_15176 : w.valuation L y < 1) : 0 < nat_deg_exists_lem w y := by
  unfold nat_deg_exists_lem
  have h0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  rw [← WithZero.exp_log h0, ← WithZero.exp_zero, WithZero.exp_lt_exp] at core_arithmetic_eq_lem_15176
  omega

theorem combinatorics_graph_lt_of_val_lem {w : CoreArithmeticInjNs2 L} {q : ℕ} (hq : Over w q) {y : L} (hy : y ≠ 0) (core_arithmetic_eq_lem_15176 : w.valuation L y < 1) :
    0 < matrix_linear_eventually_lem_124 w q y := by
  unfold matrix_linear_eventually_lem_124
  have polynomial_rings_eq_lem_1442 : (q : L) ≠ 0 := Nat.cast_ne_zero.mpr hq.1.ne_zero
  have hqv : w.valuation L (q : L) < 1 := (ideal_val_iff_lem w q).mpr hq.2
  exact div_pos (by exact_mod_cast val_lt_lem_2 hy core_arithmetic_eq_lem_15176) (by exact_mod_cast val_lt_lem_2 polynomial_rings_eq_lem_1442 hqv)

theorem witt_subspace_eq_of_prime_spectrum_lem_18 (w : CoreArithmeticInjNs2 L) (q : ℕ) {y : L} (hy : y ≠ 0) (n : ℕ) : matrix_linear_eventually_lem_124 w q (y ^ n) = n * matrix_linear_eventually_lem_124 w q y := by
  have h0 : w.valuation L y ≠ 0 := (Valuation.ne_zero_iff _).mpr hy
  unfold matrix_linear_eventually_lem_124 nat_deg_exists_lem
  rw [map_pow, ← WithZero.exp_log h0, ← WithZero.exp_nsmul, WithZero.log_exp, WithZero.log_exp]
  simp only [nsmul_eq_mul, Int.cast_neg, Int.cast_mul, Int.cast_natCast]
  ring

end

theorem artin_galois_eq_lem_1372 : IsGaloisNeZeroPred := by
  intro h_step_hyp_43650 L _ _ _ d ζ x w q γ π u i k e hζ hact
  refine ⟨combinatorics_graph_eq_lem_1682 u i k hζ hact, fun hq h_diff_hyp_96 hγ hk he hfix hint coeff_ne_zero_of_val_lem => ?_⟩
  set ξ := (artinGaloisDef_1470 π u i k).ArtinGaloisStruct12 ζ x with hξ
  have h_le_hyp_352 : ζ ^ (k : ℕ) * γ ξ = ξ := combinatorics_graph_eq_lem_1682 u i k hζ hact
  have val_fld_4070 : d.factorial ≠ 0 := Nat.factorial_ne_zero d
  have h_val_hyp_90 : w.valuation L ζ = 1 := val_eq_lem_468 w val_fld_4070 hζ.pow_eq_one
  have h_step_hyp_13328 : w.valuation L ξ ≤ 1 := by
    rw [hξ, sum_mem_lem_1302]
    refine (w.valuation L).map_sum_le fun j _ => ?_
    rw [map_mul, map_pow, h_val_hyp_90, one_pow, one_mul]
    exact hint j
  have h_step_hyp_53440 : ζ ^ (k : ℕ) ≠ 1 := hζ.pow_ne_one_of_pos_of_lt hk k.isLt
  have hcop : Nat.Coprime q d.factorial := (Nat.Prime.coprime_iff_not_dvd hq.1).mpr fun h => by
    rw [hq.1.dvd_factorial] at h
    omega
  have h_eq_hyp_8786 : (ζ ^ (k : ℕ)) ^ d.factorial = 1 := by
    rw [← pow_mul, mul_comm (k : ℕ), pow_mul, hζ.pow_eq_one, one_pow]
  have hunit := val_eq_lem_380 w hq hcop val_fld_4070 h_eq_hyp_8786 h_step_hyp_53440
  have h_val_lt_hyp_36 : w.valuation L ξ < 1 := by
    have h1 := hγ.1 ξ h_step_hyp_13328
    have h2 : (1 - ζ ^ (k : ℕ)) * ξ = ζ ^ (k : ℕ) * (γ ξ - ξ) := by linear_combination -h_le_hyp_352
    have h3 : w.valuation L ((1 - ζ ^ (k : ℕ)) * ξ) < 1 := by
      rw [h2, map_mul, map_pow, h_val_hyp_90, one_pow, one_mul]
      exact h1
    rwa [map_mul, hunit, one_mul] at h3
  have h_mem_hyp_3638 : ∀ n : ℕ, γ ^ n ∈ Subgroup.zpowers γ := fun n =>
    (Subgroup.zpowers γ).pow_mem (Subgroup.mem_zpowers γ) n
  have h_eq_hyp_2746 : (γ ^ e) ξ = ξ := by
    rw [hξ, sum_mem_lem_1302, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, combinatorics_graph_eq_lem_1236 hact.1 (h_mem_hyp_3638 e), sum_lt_lem_4, hfix j]
  have h_step_hyp_28920 : ∀ n : ℕ, ζ ^ ((k : ℕ) * n) * (γ ^ n) ξ = ξ := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h_norm_hyp_56 : (γ ^ n) ζ = ζ := combinatorics_graph_eq_lem_1236 hact.1 (h_mem_hyp_3638 n)
      have h := congrArg (γ ^ n) h_le_hyp_352
      rw [map_mul, map_pow, h_norm_hyp_56] at h
      rw [pow_succ γ n, AlgEquiv.mul_apply, mul_add, pow_add, mul_one, mul_assoc, h, ih]
  have h_step_hyp_51930 : ζ ^ ((k : ℕ) * e) = 1 := by
    have h := h_step_hyp_28920 e
    rw [h_eq_hyp_2746] at h
    exact mul_right_cancel₀ coeff_ne_zero_of_val_lem (h.trans (one_mul ξ).symm)
  have h_step_hyp_53888 : γ (ξ ^ e) = ξ ^ e := by
    have h := congrArg (· ^ e) h_le_hyp_352
    rw [mul_pow, ← pow_mul, h_step_hyp_51930, one_mul] at h
    rw [map_pow]
    exact h
  have h_mem_hyp_1586 : ∀ h, IsCoreArithmeticLePred428 w h → h (ξ ^ e) = ξ ^ e := fun h hh =>
    combinatorics_graph_eq_lem_1236 h_step_hyp_53888 (hγ.2 h hh)
  obtain ⟨n, hn⟩ := h_step_hyp_43650 L w q (ξ ^ e) hq h_mem_hyp_1586
  rw [witt_subspace_eq_of_prime_spectrum_lem_18 w q coeff_ne_zero_of_val_lem e] at hn
  have hpos := combinatorics_graph_lt_of_val_lem hq coeff_ne_zero_of_val_lem h_val_lt_hyp_36
  have matrix_linear_eq_zero_lem_1192 : (0 : ℝ) < e := by exact_mod_cast he
  have core_arithmetic_le_lem_1142 : (0 : ℝ) < n := by rw [← hn]; positivity
  have hn1 : (1 : ℤ) ≤ n := by
    have : (0 : ℤ) < n := by exact_mod_cast core_arithmetic_le_lem_1142
    omega
  have h_le_hyp_3954 : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [div_le_iff₀ matrix_linear_eq_zero_lem_1192]
  linarith

end Arithmetic2.WittSubspaceWeightNs10.ArtinGaloisNs2960
