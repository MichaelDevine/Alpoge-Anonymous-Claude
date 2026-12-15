module

public import Proofs.ConvexMeasure.AnalyticZeroFreeLogPrimeDiff
public import Proofs.ZetaLSeries.AnalyticZeroFreeDedekindZetaPrime
public import Proofs.ArtinGalois.AnalyticZeroFreeArtinGaloisEq
public import Proofs.ArtinGalois.AnalyticZeroFreeTendstoLogEq
public import Proofs.ZetaLSeries.AnalyticZeroFreeLseriesPrimeSum
public import Proofs.ComplexAnalytic.AnalyticZeroFreeDiffOnDiff
public import Proofs.ZetaLSeries.AnalyticZeroFreeZetaLseriesDedekind

@[expose] public section

namespace AnalyticZeroFree

open Complex LSeries NumberField

open scoped Classical in
theorem artin_galois_prop_of_galois_lem_26 (L : Type*) [Field L] [NumberField L] [IsGalois ℚ L]
    (K : IntermediateField ℚ L)
    (h : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ConvexMeasureNs632 (idealDiscrPrimeDef L) (primeAbsDef_8 L) δ) :
    HasRightHalfZeroFreeContinuation K (1 / 2) := by
  set n : ℕ := Module.finrank ℚ L
  set IsDiffOnDiffNormMemPred : Finset (L ≃ₐ[ℚ] L) := Finset.univ.filter (· ∈ K.fixingSubgroup)
  set m : ℕ := Nat.card K.fixingSubgroup
  have h_card_hyp_40 : IsDiffOnDiffNormMemPred.card = m := by
    rw [← Nat.card_eq_finsetCard]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun c => by simp [IsDiffOnDiffNormMemPred])
  have hm0 : 0 < m := Nat.card_pos
  have core_arithmetic_le_lem_1142 : 0 < n := Module.finrank_pos
  have hcard : Fintype.card (L ≃ₐ[ℚ] L) = n := by
    rw [← Nat.card_eq_fintype_card]
    exact IsGalois.card_aut_eq_finrank ℚ L
  obtain ⟨h_ne_zero_hyp_1144, h_step_hyp_27450, -⟩ := discr_prime_lt_lem L
  have h_sum_hyp_160 : ∀ p, ∑ c ∈ IsDiffOnDiffNormMemPred, idealDiscrPrimeDef L c p ≤ 1 := fun p =>
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ IsDiffOnDiffNormMemPred)
      fun c _ _ => h_ne_zero_hyp_1144 c p).trans (h_step_hyp_27450 p)
  have h_le_hyp_13010 : ∀ c p, idealDiscrPrimeDef L c p ≤ 1 := fun c p =>
    (Finset.single_le_sum (fun c _ => h_ne_zero_hyp_1144 c p) (Finset.mem_univ c)).trans (h_step_hyp_27450 p)
  set D : ℕ := (discr L).natAbs
  have hD0 : D ≠ 0 := by simp [D, discr_ne_zero]
  set S : Finset ℕ := Finset.range (D + 1)
  set r : ℕ → ℝ := fun p => (idealNormIdealPrimeDef K p : ℝ) with hr
  have h_card_hyp_132 : ∀ p, p.Prime → ¬ p ∣ D → r p = n / m * ∑ c ∈ IsDiffOnDiffNormMemPred, idealDiscrPrimeDef L c p := by
    intro p hp h_nat_deg_hyp
    exact finrank_card_mem_of_discr_prime_lem L K hp (fun hd => h_nat_deg_hyp (Int.natCast_dvd.1 hd))
  have hoff : ∀ p ∉ S, p.Prime → r p - n / m * ∑ c ∈ IsDiffOnDiffNormMemPred, idealDiscrPrimeDef L c p = 0 := by
    intro p hpS hp
    have h_nat_deg_hyp : ¬ p ∣ D := fun hd => hpS (Finset.mem_range.2 (Nat.lt_succ_of_le
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) hd)))
    rw [h_card_hyp_132 p hp h_nat_deg_hyp, sub_self]
  set artinGaloisDef_710 : ℕ → ℂ := lseriesPrimeSumDef fun p => (idealNormIdealPrimeDef K p : ℂ) with hfK
  set a : (L ≃ₐ[ℚ] L) → ℕ → ℂ := fun c => lseriesPrimeSumDef fun p => (idealDiscrPrimeDef L c p : ℂ) with ha
  set g : ℕ → ℂ := fun p => ((r p - n / m * ∑ c ∈ IsDiffOnDiffNormMemPred, idealDiscrPrimeDef L c p : ℝ) : ℂ) with hg
  have h_step_hyp_2866 : ∀ p ∉ S, p.Prime → g p = 0 := fun p hpS hp => by
    simp only [g, hoff p hpS hp, ofReal_zero]
  have core_arithmetic_eq_lem_22782 : ∀ p, p.Prime → ‖(idealNormIdealPrimeDef K p : ℂ)‖ ≤ n + ∑ q ∈ S, r q := by
    intro p hp
    rw [norm_natCast]
    change r p ≤ _
    have hS0 : 0 ≤ ∑ q ∈ S, r q := Finset.sum_nonneg fun q _ => Nat.cast_nonneg _
    by_cases h_nat_deg_hyp : p ∣ D
    · have hpS : p ∈ S := Finset.mem_range.2 (Nat.lt_succ_of_le
        (Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) h_nat_deg_hyp))
      have := Finset.single_le_sum (f := r) (fun q _ => Nat.cast_nonneg _) hpS
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · rw [h_card_hyp_132 p hp h_nat_deg_hyp]
      have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      have hnm : (n : ℝ) / m ≤ n := div_le_self (Nat.cast_nonneg n) hm1
      have := mul_le_mul_of_nonneg_left (h_sum_hyp_160 p) (div_nonneg (Nat.cast_nonneg n)
        (Nat.cast_nonneg m))
      linarith
  have hab : ∀ c p, p.Prime → ‖(idealDiscrPrimeDef L c p : ℂ)‖ ≤ 1 := fun c p _ => by
    rw [norm_real, Real.norm_eq_abs, abs_of_nonneg (h_ne_zero_hyp_1144 c p)]
    exact h_le_hyp_13010 c p
  have hsplit : logMul artinGaloisDef_710 = (n / m : ℂ) • (∑ c ∈ IsDiffOnDiffNormMemPred, logMul (a c)) + logMul (lseriesPrimeSumDef g) := by
    funext k
    simp only [logMul, hfK, ha, hg, lseriesPrimeSumDef, Pi.add_apply, Pi.smul_apply, Finset.sum_apply,
      smul_eq_mul]
    split_ifs with hk
    · push_cast [hr]
      rw [← Finset.mul_sum]
      ring
    · simp
  have h_log_le_hyp_550 : logMul (lseriesPrimeSumDef g) = lseriesPrimeSumDef fun p => log p * g p := by
    funext k
    simp only [logMul, lseriesPrimeSumDef]
    split_ifs <;> simp
  have h_le_hyp_10438 : ∀ p ∉ S, p.Prime → log p * g p = 0 := fun p hpS hp => by rw [h_step_hyp_2866 p hpS hp, mul_zero]
  have hE : Differentiable ℂ (LSeries (logMul (lseriesPrimeSumDef g))) := by
    rw [h_log_le_hyp_550]
    exact lseries_diff_prop_of_prime_lem h_le_hyp_10438
  have hQ := artin_galois_eq_lem_9826 L
  have h_eq_hyp_5158 := discr_prime_lt_lem L
  have hcont : ∀ δ : ℝ, 0 < δ → δ < 1 / 2 → ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G {w : ℂ | 1 - δ < w.re} ∧
        ∀ w : ℂ, 1 < w.re → G w = LSeries (logMul artinGaloisDef_710) w - 1 / (w - 1) := by
    intro δ hδ prop_fld_1140
    choose u hud hu using fun c =>
      log_prime_prop_of_diff_on_diff_lem_2 h_eq_hyp_5158 hQ hδ prop_fld_1140.le (h δ hδ prop_fld_1140) c
    refine ⟨fun w => (n / m : ℂ) * ∑ c ∈ IsDiffOnDiffNormMemPred, u c w + LSeries (logMul (lseriesPrimeSumDef g)) w, ?_, ?_⟩
    · exact ((DifferentiableOn.fun_sum fun c _ => hud c).const_mul _).add hE.differentiableOn
    · intro w hw
      have hsa : ∀ c, LSeriesSummable (logMul (a c)) w := fun c =>
        lseries_prop_of_prime_norm_lem (hab c) hw
      have hsg : LSeriesSummable (logMul (lseriesPrimeSumDef g)) w :=
        lseries_prop_of_prime_norm_lem (prime_norm_sum_le_lem h_step_hyp_2866) hw
      have huc : ∀ c, LSeries (logMul (a c)) w = u c w + 1 / (n : ℂ) / (w - 1) := fun c => by
        have e1 := lseries_prime_eq_of_sum_lem (fun k => (idealDiscrPrimeDef L c k * Real.log k : ℂ)) w
        have e2 := log_eq_lem_212 (idealDiscrPrimeDef L c)
        rw [hu c w hw, hcard, e1, show a c = lseriesPrimeSumDef fun k => (idealDiscrPrimeDef L c k : ℂ) from rfl, e2]
        ring
      rw [hsplit, LSeries_add ((LSeriesSummable.sum fun c _ => hsa c).smul _) hsg, LSeries_smul,
        LSeries_sum fun c _ => hsa c]
      simp only [huc, Finset.sum_add_distrib, Finset.sum_const, h_card_hyp_40, nsmul_eq_mul]
      have hw1 : w - 1 ≠ 0 := by
        intro h0
        have := congrArg Complex.re h0
        simp only [sub_re, one_re, zero_re] at this
        linarith
      have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast core_arithmetic_le_lem_1142.ne'
      have hm' : (m : ℂ) ≠ 0 := by exact_mod_cast hm0.ne'
      field_simp
      ring
  obtain ⟨G, h_eq_hyp_7670, h_le_hyp_14450⟩ := complex_analytic_lt_of_diff_on_diff_lem hcont
  obtain ⟨infPlaceFinPlaceDiscrDef, h_nat_deg_le_hyp_12, hζ⟩ := dedekind_zeta_prime_lt_of_diff_on_diff_lem K
  have habs : abscissaOfAbsConv artinGaloisDef_710 ≤ 1 := zeta_lseries_le_of_prime_norm_lem core_arithmetic_eq_lem_22782
  refine zeta_lseries_prop_of_dedekind_zeta_diff_on_lem K (P := LSeries artinGaloisDef_710) (h := infPlaceFinPlaceDiscrDef) (G := G) h_nat_deg_le_hyp_12 h_eq_hyp_7670
    (fun w hw => ?_) (fun w hw => ?_)
  · have hd := LSeries_hasDerivAt (f := artinGaloisDef_710) (s := w) (habs.trans_lt (by exact_mod_cast hw))
    convert hd using 1
    rw [h_le_hyp_14450 w hw]
    ring
  · have matrix_linear_eq_lem_9940 := lseries_prime_eq_of_sum_lem (fun k => (idealNormIdealPrimeDef K k : ℂ)) w
    rw [hζ w hw, matrix_linear_eq_lem_9940]

end AnalyticZeroFree
