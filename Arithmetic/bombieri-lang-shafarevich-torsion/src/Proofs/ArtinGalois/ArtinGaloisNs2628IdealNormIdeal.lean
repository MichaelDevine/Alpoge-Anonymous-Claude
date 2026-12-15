import Proofs.CoreArithmetic.CoreArithmeticUnitPart7
import Proofs.AbelianHeights.LinearRecurrenceNs142PrimeSpectrumAbs

namespace ArtinGaloisNs2628

open NumberField Module Real SchemesCurvesGaloisNs4 Finset IsDedekindDomain

variable {K L : AlgClosureLoc10} [NumberField K] [NumberField L]

theorem ideal_norm_ideal_finrank_le_lem_10 {Q : ℕ} (hQ : Q ≠ 0) (T : Finset (ArtinGaloisNs2550 L)) (h : ∀ w ∈ T, CoreArithmeticNs1746 w Q) :
    ∑ w ∈ T, log (Ideal.absNorm w.asIdeal) ≤ finrank ℚ L * log Q := by
  have coeff_ne_zero_of_val_lem (w : ArtinGaloisNs2550 L) : Ideal.absNorm w.asIdeal ≠ 0 := mt Ideal.absNorm_eq_zero_iff.1 w.ne_bot
  have hd : ∏ w ∈ T, w.asIdeal ∣ Ideal.span {(Q : 𝓞 L)} := prod_dvd_of_coprime
    (fun v _ w _ hvw => v.isCoprime_of_ne w hvw) fun w hw => Ideal.dvd_span_singleton.2 (by simpa [CoreArithmeticNs1746] using h w hw)
  have := Nat.le_of_dvd (pow_pos hQ.bot_lt _) (Ideal.absNorm_span_natCast (S := 𝓞 L) Q ▸ map_dvd Ideal.absNorm hd)
  rw [map_prod, RingOfIntegers.rank] at this
  rw [← log_prod fun w _ => Nat.cast_ne_zero.2 (coeff_ne_zero_of_val_lem w), ← log_pow, ← Nat.cast_prod]
  exact log_le_log (Nat.cast_pos.2 (prod_pos fun w _ => (coeff_ne_zero_of_val_lem w).bot_lt)) (by exact_mod_cast this)

theorem ideal_eq_lem [Algebra K L] (hKL : ∀ x : K, (algebraMap K L x : AlgebraicNumbers) = x) (v : ArtinGaloisNs2550 L)
    (h : ∀ g, IsCoreArithmeticLePred428 (v.under (𝓞 K)) g → ∀ z ∈ L, g.1 z = z) : v.asIdeal.ramificationIdx (𝓞 K) = 1 := by
  obtain ⟨E⟩ := SchemesCurvesNs36.core_arithmetic_eq_lem_4310 v
  obtain ⟨t, ht⟩ := v.valuation_exists_uniformizer L
  obtain ⟨y, hy⟩ := ArtinGaloisNs790.ArtinGaloisNs2322.artin_galois_eq_lem_9026 K E.p E.e t fun g hg =>
    h g ⟨⟨E.p, E.e, fun z => (E.above (algebraMap _ _ z)).trans (by rw [← hKL]; rfl)⟩, hg⟩ t t.2
  rw [← hKL] at hy
  have h0 : t ≠ 0 := fun e => WithZero.exp_ne_zero (by rw [← ht, e, map_zero])
  have le {a b : L} (hb : b ≠ 0) (e : ‖E.e a‖ = ‖E.e b‖) : v.valuation L a ≤ v.valuation L b := by
    rw [← div_le_one₀ (zero_lt_iff.2 ((map_ne_zero _).2 hb)), ← map_div₀, SchemesCurvesNs36.ArtinGaloisNs896.val_le_lem_2 E,
      IntermediateField.coe_div, map_div₀, norm_div, e]
    exact div_self_le_one _
  have e := le_antisymm (le h0 hy.symm) (le (fun e => h0 (by simpa [e] using hy)) hy)
  have : v.asIdeal.LiesOver (v.under (𝓞 K)).asIdeal := ⟨rfl⟩
  rw [ht, ← (v.under (𝓞 K)).valuation_liesOver L v y] at e
  replace e := congrArg WithZero.log e
  rw [WithZero.log_pow, WithZero.log_exp, nsmul_eq_mul,
    Ideal.ramificationIdx'_eq_ramificationIdx _ _ (v.under (𝓞 K)).ne_bot] at e
  simpa using Int.eq_one_or_neg_one_of_mul_eq_neg_one e

theorem ideal_norm_ideal_discr_le_lem : ∃ Φ : ℕ → ℕ, ∀ (K L : AlgClosureLoc10) [NumberField K] [NumberField L] (n : ℕ) (S : Finset (ArtinGaloisNs2550 K)),
    K ≤ L → finrank ℚ L ≤ n → (∀ w ∉ S, ¬ CoreArithmeticNs1746 w n.factorial → ∀ g, IsCoreArithmeticLePred428 w g → ∀ z ∈ L, g.1 z = z) →
      log |(discr L : ℝ)| / finrank ℚ L ≤
        (∑ w ∈ S, log (Ideal.absNorm w.asIdeal) + log |(discr K : ℝ)|) / finrank ℚ K + Φ n := by
  classical
  obtain ⟨Φ, -, hΦ⟩ := LinearRecurrenceNs142.prime_spectrum_ideal_finrank_exists_lem
  refine ⟨fun n => n.factorial + Φ n, fun K L _ _ n S le hn h => ?_⟩
  let _ := (IntermediateField.inclusion le).toRingHom.toAlgebra
  have fin : {w : ArtinGaloisNs2550 K | CoreArithmeticNs1746 w n.factorial}.Finite :=
    (Ideal.finite_factors (I := Ideal.span {((n.factorial : ℤ) : 𝓞 K)}) (by simpa using n.factorial_ne_zero)).subset
      fun v => Ideal.dvd_span_singleton.2
  have h₁ := hΦ K L n (S ∪ fin.toFinset) hn fun v core_arithmetic_eq_lem_15176 => ideal_eq_lem (fun _ => rfl) v
    (h _ (mt (mem_union_left _) core_arithmetic_eq_lem_15176) fun c => core_arithmetic_eq_lem_15176 (mem_union_right _ (fin.mem_toFinset.2 c)))
  have h₂ := (ideal_norm_ideal_finrank_le_lem_10 n.factorial_ne_zero _ fun w => fin.mem_toFinset.1).trans
    (mul_le_mul_of_nonneg_left (log_le_self (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  have h₃ := sum_union_inter (s₁ := S) (s₂ := fin.toFinset) (f := fun w => log (Ideal.absNorm w.asIdeal))
  have h₄ (T : Finset (ArtinGaloisNs2550 K)) : 0 ≤ ∑ w ∈ T, log (Ideal.absNorm w.asIdeal) := by positivity
  have hK : (1 : ℝ) ≤ finrank ℚ K := Nat.one_le_cast.2 finrank_pos
  have hL : (1 : ℝ) ≤ finrank K L := Nat.one_le_cast.2 finrank_pos
  simp only [LinearRecurrenceNs142.IsSumLtPred, LinearRecurrenceNs142.idealNormIdealDiscrDef_2] at h₁
  rw [← finrank_mul_finrank ℚ K L, Nat.cast_mul, div_le_iff₀ (by positivity), add_mul, ← mul_assoc,
    div_mul_cancel₀ _ (by positivity), Nat.cast_add]
  nlinarith [h₄ (S ∪ fin.toFinset), mul_le_mul_of_nonneg_left ((le_add_of_nonneg_right (h₄ _)).trans
    (h₃.trans_le (add_le_add_right h₂ _))) (zero_le_one.trans hL),
    mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le hK hL) (Φ n).cast_nonneg]

end ArtinGaloisNs2628
