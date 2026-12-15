module

public import Proofs.ZetaLSeries.ZetaLSeriesNsLogPrimeEq
public import Proofs.ZetaLSeries.MatrixLinearNs510ZmodEqIdeal
public import Proofs.ZetaLSeries.MatrixLinearNs510SumEqZero
public import Proofs.ZetaLSeries.AnalyticZeroFreeLseriesPrimeSum

@[expose] public section

namespace AnalyticZeroFree.MatrixLinearNs510

open NumberField

theorem log_prime_prop_of_diff_on_diff_lem_4 (hB : GaloisStruct8) {N : ℕ} [NeZero N]
    {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {w : ℂ | 1 / 2 < w.re} ∧ ∀ w : ℂ, 1 < w.re →
      G w = ∑' p : Nat.Primes, (χ (p : ℕ) * (Real.log p : ℂ)) * (p : ℂ) ^ (-w) := by
  obtain ⟨G, hG, h_deriv_eq_hyp_16⟩ := log_prime_prop_of_galois_diff_on_lem_2 (CyclotomicField N ℚ)
    (hB (CyclotomicField N ℚ)) (zetaLseriesDef_10 N χ)
  set f₁ : ℕ → ℂ := fun n =>
    (∑ c, zetaLseriesDef_10 N χ c * (idealDiscrPrimeDef (CyclotomicField N ℚ) c n : ℂ)) * (Real.log n : ℂ)
    with hf₁
  set f₂ : ℕ → ℂ := fun n => χ n * (Real.log n : ℂ) with hf₂
  set g : ℕ → ℂ := fun n => f₁ n - f₂ n with hg
  set D : ℤ := discr (CyclotomicField N ℚ) with hD
  have h_lt_hyp_780 : 0 < D.natAbs := Int.natAbs_pos.mpr (discr_ne_zero _)
  have h_le_hyp_1950 : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  set S : Finset ℕ := Finset.range (N + D.natAbs + 1) with hS
  have h_mem_hyp_1406 : ∀ n ∉ S, n.Prime → g n = 0 := by
    intro n hn hp
    have hlt : N + D.natAbs + 1 ≤ n := by simpa [hS] using hn
    have h_dvd_hyp_62 : ¬ n ∣ N := fun h => by have := Nat.le_of_dvd h_le_hyp_1950 h; omega
    have h_nat_deg_hyp : ¬ (n : ℤ) ∣ D := fun h => by
      have := Nat.le_of_dvd h_lt_hyp_780 (Int.natCast_dvd.mp h); omega
    simp only [hg, hf₁, hf₂]
    rw [sum_eq_of_discr_prime_lem N χ hp h_dvd_hyp_62 h_nat_deg_hyp, sub_self]
  have hdiff := lseries_diff_prop_of_prime_lem h_mem_hyp_1406
  refine ⟨fun w => G w - LSeries (AnalyticZeroFree.lseriesPrimeSumDef g) w, hG.sub hdiff.differentiableOn, ?_⟩
  intro w hw
  have h_log_sum_mem_hyp_2 : LSeriesSummable (AnalyticZeroFree.lseriesPrimeSumDef f₂) w := by
    have h := AnalyticZeroFree.lseries_prop_of_prime_norm_lem (g := fun n => χ n) (C := 1)
      (fun n _ => DirichletCharacter.norm_le_one χ n) hw
    convert h using 1
    funext n
    simp only [LSeries.logMul, AnalyticZeroFree.lseriesPrimeSumDef, hf₂]
    split_ifs
    · rw [← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n)]
      ring
    · simp
  have h_sum_le_hyp_122 : LSeriesSummable (AnalyticZeroFree.lseriesPrimeSumDef g) w := by
    refine summable_of_ne_finset_zero (s := S) fun n hn => ?_
    simp [LSeries.term, AnalyticZeroFree.zeta_lseries_eq_zero_of_prime_lem_2 h_mem_hyp_1406 hn]
  have hsplit : AnalyticZeroFree.lseriesPrimeSumDef f₁ = AnalyticZeroFree.lseriesPrimeSumDef f₂ + AnalyticZeroFree.lseriesPrimeSumDef g := by
    funext n
    simp only [AnalyticZeroFree.lseriesPrimeSumDef, Pi.add_apply, hg]
    split_ifs <;> ring
  have h₁ := AnalyticZeroFree.lseries_prime_eq_of_sum_lem f₁ w
  have h₂ := AnalyticZeroFree.lseries_prime_eq_of_sum_lem f₂ w
  simp only [hf₁] at h₁
  simp only [hf₂] at h₂
  show G w - LSeries (AnalyticZeroFree.lseriesPrimeSumDef g) w = _
  rw [h_deriv_eq_hyp_16 w hw, sum_eq_zero_lem_82 hχ, zero_div, zero_div, sub_zero, h₁, h₂, hsplit,
    LSeries_add h_log_sum_mem_hyp_2 h_sum_le_hyp_122]
  ring

end AnalyticZeroFree.MatrixLinearNs510
