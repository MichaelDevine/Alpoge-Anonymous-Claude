module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly220
public import Proofs.WittSubspace.PolynomialRingsNs260WittSubspaceInf

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open MvPolynomial NumberField Height Module SharpForm IsDedekindDomain

private lemma log_height_log_abs_le_lem_12 (r : ℚ) : Real.log r.den ≤ logHeight ![(1 : ℚ), r] := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight, Rat.logHeight₁_eq_log_max]
  apply Real.log_le_log (by exact_mod_cast r.den_pos)
  exact_mod_cast le_max_right _ _

private lemma log_height_log_abs_le_lem_4 (r : ℚ) :
    Real.log (max 1 |(r : ℝ)|) ≤ logHeight ![(1 : ℚ), r] := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight, Rat.logHeight₁_eq_log_max]
  apply Real.log_le_log (by positivity)
  have hd : (1 : ℝ) ≤ r.den := by exact_mod_cast r.den_pos
  have habs : |(r : ℝ)| ≤ |(r.num : ℝ)| := by
    rw [Rat.cast_def, abs_div, abs_of_pos (by positivity : (0 : ℝ) < r.den)]
    exact div_le_self (abs_nonneg _) hd
  push_cast
  rw [Nat.cast_natAbs, Int.cast_abs]
  exact max_le (le_max_of_le_right hd) (le_max_of_le_left habs)

private lemma core_arithmetic_lt_lem_402 {ι : Type} [Fintype ι] (r : ι → ℚ) (S : Finset ℕ) (c₀ : ℕ)
    (hS : ∀ q ∈ S, q.Prime)
    (core_arithmetic_eq_lem_15176 : ∀ q ∈ S, ∀ i, padicValNat q (r i).den ≤ padicValNat q c₀) (B : ℝ)
    (hB : ∀ i, logHeight ![(1 : ℚ), r i] ≤ B) :
    ∃ n : ℕ, 0 < n ∧ (∀ q ∈ S, padicValNat q n ≤ padicValNat q c₀) ∧
      Real.log n ≤ Fintype.card ι * B ∧
      ∀ i, ∃ N : ℤ, (N : ℚ) / n = r i ∧ Arithmetic2.artinGaloisDef N ≤ (Fintype.card ι + 1) * B := by
  classical
  set n := Finset.univ.lcm (fun i => (r i).den) with hn
  have h_step_hyp_59766 : ∀ s : Finset ι, s.lcm (fun i => (r i).den) ≠ 0 := fun s => by
    rw [Ne, Finset.lcm_eq_zero_iff]; simp [Rat.den_ne_zero]
  have core_arithmetic_le_lem_1142 : 0 < n := Nat.pos_of_ne_zero (h_step_hyp_59766 _)
  have hdvd : ∀ i, (r i).den ∣ n := fun i => Finset.dvd_lcm (Finset.mem_univ i)
  have diff_on_diff_exists_lem_8 : Real.log n ≤ Fintype.card ι * B := by
    have hle : n ≤ ∏ i, (r i).den :=
      Nat.le_of_dvd (Finset.prod_pos fun i _ => (r i).den_pos) (Finset.lcm_dvd_prod _ _)
    calc Real.log n ≤ Real.log ((∏ i, (r i).den : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast core_arithmetic_le_lem_1142) (by exact_mod_cast hle)
      _ = ∑ i, Real.log (r i).den := by
          push_cast; rw [Real.log_prod]; intro i _; have := (r i).den_pos; positivity
      _ ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => (log_height_log_abs_le_lem_12 _).trans (hB i)
      _ = _ := by simp
  refine ⟨n, core_arithmetic_le_lem_1142, ?_, diff_on_diff_exists_lem_8, ?_⟩
  · intro q hq
    have hp := hS q hq
    have key : ∀ s : Finset ι,
        (s.lcm fun i => (r i).den).factorization q ≤ padicValNat q c₀ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.lcm_insert]
        change (Nat.lcm (r a).den (s.lcm fun i => (r i).den)).factorization q ≤ _
        rw [Nat.factorization_lcm (r a).den_ne_zero (h_step_hyp_59766 s), Finsupp.sup_apply]
        exact max_le (by rw [Nat.factorization_def _ hp]; exact core_arithmetic_eq_lem_15176 q hq a) ih
    rw [← Nat.factorization_def _ hp]; exact key _
  · intro i
    obtain ⟨k, hk⟩ := hdvd i
    have hden : ((r i).den : ℝ) ≠ 0 := by exact_mod_cast (r i).den_ne_zero
    have log_le_fld_16 : (((k : ℤ) * (r i).num : ℤ) : ℝ) = n * (r i : ℝ) := by
      rw [hk, Rat.cast_def]; push_cast; field_simp
    refine ⟨k * (r i).num, ?_, ?_⟩
    · have : ((((k : ℤ) * (r i).num : ℤ) : ℚ) / n : ℚ) = r i := by
        have h_le_hyp_9414 : ((r i).den : ℚ) ≠ 0 := by exact_mod_cast (r i).den_ne_zero
        have core_arithmetic_exists_lem_758 : (k : ℚ) ≠ 0 := by
          rintro h; simp only [Nat.cast_eq_zero] at h; subst h; simp at hk; omega
        rw [hk]; push_cast
        rw [mul_comm ((r i).den : ℚ), mul_div_mul_left _ _ core_arithmetic_exists_lem_758, Rat.num_div_den]
      exact this
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast core_arithmetic_le_lem_1142
      have hmax : max 1 |(((k : ℤ) * (r i).num : ℤ) : ℝ)| ≤ n * max 1 |(r i : ℝ)| := by
        rw [log_le_fld_16, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < n)]
        exact max_le (by nlinarith [le_max_left (1 : ℝ) |(r i : ℝ)|])
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
      unfold Arithmetic2.artinGaloisDef
      calc Real.log (max 1 |(((k : ℤ) * (r i).num : ℤ) : ℝ)|)
          ≤ Real.log (n * max 1 |(r i : ℝ)|) := Real.log_le_log (by positivity) hmax
        _ = Real.log n + Real.log (max 1 |(r i : ℝ)|) := by
            rw [Real.log_mul (by positivity) (by positivity)]
        _ ≤ Fintype.card ι * B + B := add_le_add diff_on_diff_exists_lem_8 ((log_height_log_abs_le_lem_4 _).trans (hB i))
        _ = _ := by ring

private lemma padic_val_le_of_prime_lem_12 {q : ℕ} [hq : Fact q.Prime] {r : ℚ} {m : ℕ}
    (h : r ≠ 0 → -(m : ℤ) ≤ padicValRat q r) : padicValNat q r.den ≤ m := by
  by_cases hd : q ∣ r.den
  · have hr : r ≠ 0 := by
      rintro rfl; simp only [Rat.den_zero, Nat.dvd_one] at hd; exact hq.out.ne_one hd
    have hnum : ¬ q ∣ r.num.natAbs := fun hn =>
      hq.out.ne_one ((Nat.Coprime.coprime_dvd_left hn r.reduced).eq_one_of_dvd hd)
    have h1 := h hr
    have h0 : padicValInt q r.num = 0 :=
      padicValInt.eq_zero_of_not_dvd (by rwa [Int.natCast_dvd])
    simp only [padicValRat, h0] at h1
    omega
  · rw [padicValNat.eq_zero_of_not_dvd hd]; exact Nat.zero_le _

section h_step_hyp_43856

variable {K : Type} [Field K] [NumberField K]

private lemma val_le_of_prime_spectrum_lem_26 {x : K} (hx : IsIntegral ℤ x)
    (w : HeightOneSpectrum (𝓞 K)) : w.valuation K x ≤ 1 := by
  have : x = algebraMap (𝓞 K) K (⟨x, hx⟩ : 𝓞 K) := rfl
  rw [this]; exact w.valuation_le_one _

private lemma val_eq_lem_284 {q m : ℕ} (hq : q.Prime) (hm : ¬ q ∣ m)
    (w : HeightOneSpectrum (𝓞 K)) (hw : (q : 𝓞 K) ∈ w.asIdeal) : w.valuation K m = 1 := by
  have hcop : IsCoprime (q : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hq).mpr hm)
  obtain ⟨a, b, hab⟩ := hcop.map (Int.castRingHom (𝓞 K))
  simp only [eq_intCast, Int.cast_natCast] at hab
  rw [show (m : K) = algebraMap (𝓞 K) K (m : 𝓞 K) by simp, w.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff]
  intro hmw
  have : (1 : 𝓞 K) ∈ w.asIdeal :=
    hab ▸ add_mem (w.asIdeal.mul_mem_left _ hw) (w.asIdeal.mul_mem_left _ hmw)
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr this)

private lemma val_eq_of_prime_spectrum_ideal_lem_26 {q : ℕ} (k : ℕ) (w : HeightOneSpectrum (𝓞 K))
    (hw : (q : 𝓞 K) ∉ w.asIdeal) : w.valuation K ((q : K) ^ k) = 1 := by
  rw [map_pow, show (q : K) = algebraMap (𝓞 K) K (q : 𝓞 K) by simp, w.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff.mpr hw, one_pow]

private lemma abelian_heights_dvd_of_prime_spectrum_ideal_lem {q : ℕ} (hq : q.Prime) {x : K}
    (hx : ∀ w : HeightOneSpectrum (𝓞 K), (q : 𝓞 K) ∈ w.asIdeal → w.valuation K x ≤ 1) :
    ∃ m : ℕ, ¬ q ∣ m ∧ IsIntegral ℤ ((m : K) * x) := by
  have halg : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨y, hy0, hy⟩ := halg.exists_integral_multiple
  obtain ⟨k, m, hm, h_step_hyp_56996⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hy0) q
    hq.ne_one
  refine ⟨m, hm, ?_⟩
  have hyv : ∀ w : HeightOneSpectrum (𝓞 K), w.valuation K ((y.natAbs : K) * x) ≤ 1 := by
    intro w
    have h := val_le_of_prime_spectrum_lem_26 hy w
    rw [zsmul_eq_mul] at h
    rcases Int.natAbs_eq y with hy' | hy'
    · rw [hy'] at h; simpa using h
    · rw [hy'] at h; simpa using h
  have hint : ∀ w : HeightOneSpectrum (𝓞 K), w.valuation K ((m : K) * x) ≤ 1 := by
    intro w
    by_cases hw : (q : 𝓞 K) ∈ w.asIdeal
    · rw [map_mul, val_eq_lem_284 hq hm w hw, one_mul]; exact hx w hw
    · have h2 := hyv w
      rw [h_step_hyp_56996] at h2; push_cast at h2
      rwa [mul_assoc, map_mul, val_eq_of_prime_spectrum_ideal_lem_26 k w hw, one_mul] at h2
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K _ hint
  rw [← hz]; exact z.isIntegral_coe

private lemma val_le_of_prime_spectrum_ideal_lem_2 {q m : ℕ} (hq : q.Prime) (hm : ¬ q ∣ m) {x : K}
    (hx : IsIntegral ℤ ((m : K) * x)) (w : HeightOneSpectrum (𝓞 K))
    (hw : (q : 𝓞 K) ∈ w.asIdeal) : w.valuation K x ≤ 1 := by
  have h := val_le_of_prime_spectrum_lem_26 hx w
  rwa [map_mul, val_eq_lem_284 hq hm w hw, one_mul] at h

end h_step_hyp_43856

private lemma val_le_of_prime_spectrum_ideal_lem_12 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {q : ℕ} (hq : q.Prime) {x : L}
    (hx : ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
      w.valuation L' (algebraMap L L' x) ≤ 1)
    (v : HeightOneSpectrum (𝓞 L)) (core_arithmetic_eq_lem_15176 : (q : 𝓞 L) ∈ v.asIdeal) : v.valuation L x ≤ 1 := by
  obtain ⟨m, hm, hint⟩ := abelian_heights_dvd_of_prime_spectrum_ideal_lem hq hx
  have : IsIntegral ℤ ((m : L) * x) := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ L L') (algebraMap L L').injective]
    simpa using hint
  exact val_le_of_prime_spectrum_ideal_lem_2 hq hm this v core_arithmetic_eq_lem_15176

private lemma finrank_nat_deg_eq_lem_6 {K : Type} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) : (minpoly ℚ θ).natDegree = finrank ℚ K := by
  rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral θ), hθ,
    IntermediateField.finrank_top']

private lemma artin_galois_eq_of_finrank_sum_lem_2 {K : Type} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {c c' : Fin (finrank ℚ K) → ℚ}
    (h : ∑ k, (c k : K) * θ ^ (k : ℕ) = ∑ k, (c' k : K) * θ ^ (k : ℕ)) : c = c' := by
  have hli := (linearIndependent_pow (K := ℚ) θ).comp (Fin.cast (finrank_nat_deg_eq_lem_6 hθ).symm)
    (Fin.cast_injective _)
  have := Fintype.linearIndependent_iff.mp hli (fun k => c k - c' k) (by
    simp only [Function.comp_apply, Fin.val_cast, sub_smul, Finset.sum_sub_distrib, Rat.smul_def]
    exact sub_eq_zero.mpr h)
  funext k; exact sub_eq_zero.mp (this k)

private lemma coeff_eq_lem_226 {K : Type} [Field K] [NumberField K] (θ : 𝓞 K) (k : ℕ) :
    ((minpoly ℚ (θ : K)).coeff k).den = 1 := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θ.isIntegral_coe, Polynomial.coeff_map]
  simp

private lemma finrank_eq_of_coeff_lem {K : Type} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {n : ℤ} {N : Fin (finrank ℚ K) → ℤ}
    (hN : ∀ k, (N k : ℚ) / n = (minpoly ℚ θ).coeff k) :
    minpoly ℚ θ = polySumDef_2 (finrank ℚ K) n N := by
  conv_lhs => rw [(minpoly.monic (Algebra.IsIntegral.isIntegral θ)).as_sum]
  rw [finrank_nat_deg_eq_lem_6 hθ, polySumDef_2, ← Fin.sum_univ_eq_sum_range
    (fun k => Polynomial.C ((minpoly ℚ θ).coeff k) * Polynomial.X ^ k)]
  simp only [hN]

private lemma artin_galois_prop_of_sum_lem_36 {K : Type} [Field K] [CharZero K] {m : ℕ} {θ : K} {n : ℤ}
    {N : Fin m → ℤ} {c : Fin m → ℚ} {α : K} (hα : α = ∑ k, (c k : K) * θ ^ (k : ℕ))
    (hN : ∀ k, (N k : ℚ) / n = c k) : IsPolySumEqPred θ n N α := by
  rw [IsPolySumEqPred, hα]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hN k]; push_cast; rfl

private lemma val_le_of_mvpoly_poly_lem_2 {K : Type} [Field K] [NumberField K] {σ : Type}
    (w : HeightOneSpectrum (𝓞 K)) (P : MvPolynomial σ ℤ) (x : σ → K)
    (hx : ∀ i, w.valuation K (x i) ≤ 1) : w.valuation K (aeval x P) ≤ 1 := by
  have : aeval x P ∈ (w.valuation K).integer := by
    rw [aeval_def]
    exact eval₂_mem (fun i _ => by rw [eq_intCast]; exact intCast_mem _ _)
      (fun i => (Valuation.mem_integer_iff _ _).mpr (hx i))
  exact this

private lemma abelian_heights_prop_of_prime_spectrum_padic_val_lem {K : Type} [Field K] [NumberField K] {S : Finset ℕ} {c₀ : ℕ}
    (hS : ∀ q ∈ S, q.Prime) {θ : 𝓞 K} (hθ : IntermediateField.adjoin ℚ {(θ : K)} = ⊤)
    (hidx : ∀ q ∈ S, padicValNat q (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index ≤
      padicValNat q c₀)
    (hbc : ∀ (q : Nat.Primes) (α : K), (∀ w : HeightOneSpectrum (𝓞 K),
      ((q : ℕ) : 𝓞 K) ∈ w.asIdeal → w.valuation K α ≤ 1) →
      ∃ c : Fin (finrank ℚ K) → ℚ, α = ∑ k, (c k : K) * (θ : K) ^ (k : ℕ) ∧
        ∀ k, c k ≠ 0 → -(padicValNat (q : ℕ)
          (Algebra.adjoin ℤ {θ}).toSubmodule.toAddSubgroup.index : ℤ) ≤ padicValRat (q : ℕ) (c k))
    {C₁ : ℝ} (hch : ∀ α : K, ∃ c : Fin (finrank ℚ K) → ℚ,
      α = ∑ k, (c k : K) * (θ : K) ^ (k : ℕ) ∧ ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₁ * (logHeight ![(1 : K), (θ : K)] + logHeight ![(1 : K), α] + 1))
    (α : K) (hα : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 K), (q : 𝓞 K) ∈ w.asIdeal →
      w.valuation K α ≤ 1) :
    ∃ c : Fin (finrank ℚ K) → ℚ, α = ∑ k, (c k : K) * (θ : K) ^ (k : ℕ) ∧
      (∀ k, ∀ q ∈ S, padicValNat q (c k).den ≤ padicValNat q c₀) ∧
      ∀ k, logHeight ![(1 : ℚ), c k] ≤
        C₁ * (logHeight ![(1 : K), (θ : K)] + logHeight ![(1 : K), α] + 1) := by
  obtain ⟨c, hc, h_le_hyp_11060⟩ := hch α
  refine ⟨c, hc, fun k q hq => ?_, h_le_hyp_11060⟩
  obtain ⟨c', hc', h_exp_le_hyp_16⟩ := hbc ⟨q, hS q hq⟩ α (hα q hq)
  have hcc : c = c' := artin_galois_eq_of_finrank_sum_lem_2 hθ (hc.symm.trans hc')
  have : Fact q.Prime := ⟨hS q hq⟩
  exact (padic_val_le_of_prime_lem_12 (by rw [hcc]; exact h_exp_le_hyp_16 k)).trans (hidx q hq)

private lemma abelian_heights_le_lem_328 {h C X : ℝ} {f d : ℕ} (hf : 0 < f) (hfd : f ≤ d)
    (hX : 0 ≤ X) (H : h / f ≤ C * X) : h ≤ d * (max C 0 * X) := by
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have h1 : h ≤ (max C 0 * X) * f := by
    rw [div_le_iff₀ hf'] at H
    exact H.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hX) hf'.le)
  have h2 : (max C 0 * X) * f ≤ (max C 0 * X) * d :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hfd) (mul_nonneg (le_max_right _ _) hX)
  linarith

private lemma abelian_heights_le_lem_546 {C Y Y' : ℝ} (hY : 0 ≤ Y) (h_step_hyp_18690 : Y ≤ Y') :
    C * Y ≤ max C 0 * Y' :=
  (mul_le_mul_of_nonneg_right (le_max_left _ _) hY).trans
    (mul_le_mul_of_nonneg_left h_step_hyp_18690 (le_max_right _ _))

private lemma log_height_le_lem_112 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (x : L) :
    logHeight ![(1 : L), x] ≤ logHeight ![(1 : L'), algebraMap L L' x] := by
  have IsPolyCoeffNatDegLePred6 : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have h_finrank_lt_hyp_8 : 0 < finrank ℚ L' := Module.finrank_pos
  have hrel : 1 ≤ finrank L L' :=
    Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at IsPolyCoeffNatDegLePred6; omega
  have core_arithmetic_eq_lem_15176 : ![(1 : L'), algebraMap L L' x] = algebraMap L L' ∘ ![(1 : L), x] := by
    funext i; fin_cases i <;> simp
  rw [core_arithmetic_eq_lem_15176, Arithmetic2.PolynomialRingsNs260.log_height_finrank_eq_lem_34]
  exact le_mul_of_one_le_left (logHeight_nonneg _) (by exact_mod_cast hrel)

private lemma abelian_heights_eq_of_computable_lem_2 {F : ℕ → ℕ} (hF : Computable F) :
    Computable fun N : ℕ => ((4 + 3 * N) * (N + 1) + 1) * (F N * (2 * N * N + 1)) := by
  have hM : Primrec fun N : ℕ => (4 + 3 * N) * (N + 1) + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp
      (Primrec.nat_add.comp (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id))
      (Primrec.nat_add.comp Primrec.id (Primrec.const 1))) (Primrec.const 1)
  have hB : Primrec fun N : ℕ => 2 * N * N + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      Primrec.id) (Primrec.const 1)
  exact Primrec.nat_mul.to_comp.comp hM.to_comp (Primrec.nat_mul.to_comp.comp hF hB.to_comp)

theorem computable_eq_lem_392 : IsWittSubspaceEqPred1518 := by
  rintro ⟨IsFinrankExistsPred178, -, hBC⟩ ⟨FC, h_step_hyp_51402, h_le_hyp_9776⟩
  refine ⟨fun N _ => ((4 + 3 * N) * (N + 1) + 1) * (FC N * (2 * N * N + 1)),
    (abelian_heights_eq_of_computable_lem_2 h_step_hyp_51402).comp Computable.fst, ?_⟩
  intro 𝒞 N g d K h_step_hyp_32784 c₀ a₀ α hsize _ h_le_hyp_7720 _ h_step_hyp_10882 L L' _ _ _ _ _ t y IsMvpolyPolyExistsPred176 S hS h_step_hyp_58940 hvalid hprim
    h_step_hyp_16906 h_step_hyp_7972 matrix_linear_exists_lem_288 hG hA
  obtain ⟨-, -, -, -, -, -, h_le_hyp_7372, h_le_hyp_1516, h_nat_deg_lt_hyp_10, -⟩ := hsize
  have hC₁ := h_le_hyp_9776 N d h_le_hyp_7720
  have hC₂ := hBC N d 0 h_le_hyp_7720 (Nat.zero_le _)
  generalize h_step_hyp_22986 : ((FC N : ℕ) : ℝ) = C₁ at hC₁
  generalize h_step_hyp_53406 : ((h_step_hyp_32784 : ℕ) : ℝ) = C₀ at h_step_hyp_16906 h_step_hyp_7972 matrix_linear_exists_lem_288 hG hA
  set M : ℕ := (4 + Fintype.card 𝒞.θ + Fintype.card 𝒞.η + Fintype.card 𝒞.Φ) * (d + 1) with hM
  beta_reduce
  set coreArithmeticDef_2528 : ℕ := ((4 + 3 * N) * (N + 1) + 1) * (FC N * (2 * N * N + 1)) with h_mem_hyp_2840
  have IsPolyCoeffNatDegLePred6 : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have h_finrank_lt_hyp_8 : 0 < finrank ℚ L' := Module.finrank_pos
  have h_lt_hyp_998 : 0 < finrank ℚ L := Module.finrank_pos
  have hrel : 0 < finrank L L' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at IsPolyCoeffNatDegLePred6; omega
  have h_finrank_le_hyp_170 : finrank ℚ L' ≤ d := h_step_hyp_58940.1
  have h_eq_hyp_5348 : finrank ℚ L ≤ d := (IsPolyCoeffNatDegLePred6 ▸ Nat.le_mul_of_pos_right _ hrel).trans h_finrank_le_hyp_170
  set X := logHeightFinrankDef_4 t + 1 with h_step_hyp_53260
  have hX1 : 1 ≤ X := by
    have : 0 ≤ logHeightFinrankDef_4 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    linarith
  have h_step_hyp_61424 : 0 ≤ X := by linarith
  set C₀' := max C₀ 0 with h_le_hyp_11678
  set C₁' := max C₁ 0 with h_eq_hyp_9318
  have h_le_hyp_1294 : 0 ≤ C₀' := le_max_right _ _
  have h_le_hyp_9842 : 0 ≤ C₁' := le_max_right _ _
  have hconst : ((M : ℝ) + 1) * (C₁' * (2 * d * C₀' + 1)) ≤ coreArithmeticDef_2528 := by
    have hMN : M ≤ (4 + 3 * N) * (N + 1) := by
      rw [hM]; exact Nat.mul_le_mul (by omega) (by omega)
    have h_step_hyp_48362 : C₁' = FC N := by rw [h_eq_hyp_9318, ← h_step_hyp_22986]; exact max_eq_left (Nat.cast_nonneg _)
    have h_le_hyp_5382 : C₀' ≤ N := by
      rw [h_le_hyp_11678, ← h_step_hyp_53406]; exact max_le (by exact_mod_cast h_step_hyp_10882) (Nat.cast_nonneg _)
    have h_le_hyp_13176 : (d : ℝ) ≤ N := by exact_mod_cast h_le_hyp_7720
    have h_le_hyp_7792 : (M : ℝ) ≤ (4 + 3 * N) * (N + 1) := by exact_mod_cast hMN
    rw [h_step_hyp_48362, h_mem_hyp_2840]; push_cast
    gcongr
  set T : ℝ := d * (C₀' * X) with hT
  have val_fld_2864 : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h_le_hyp_1294 h_step_hyp_61424)
  obtain ⟨h_mem_hyp_1162, h_step_hyp_22226, -, h_ne_zero_hyp_1506, -⟩ := hvalid
  obtain ⟨⟨θ, h_norm_hyp_162, h_step_hyp_25792⟩, ⟨θ', h_step_hyp_5044, h_step_hyp_44858⟩, h_ideal_hyp_96⟩ := hprim
  rw [h_step_hyp_5044] at h_mem_hyp_1162 h_step_hyp_16906
  rw [h_norm_hyp_162] at h_step_hyp_22226 h_step_hyp_7972
  have h_log_height_hyp_66 : logHeight ![(1 : L'), (θ' : L')] ≤ T := abelian_heights_le_lem_328 h_finrank_lt_hyp_8 h_finrank_le_hyp_170 h_step_hyp_61424 h_step_hyp_16906
  have h_log_height_hyp_52 : logHeight ![(1 : L), (θ : L)] ≤ T := abelian_heights_le_lem_328 h_lt_hyp_998 h_eq_hyp_5348 h_step_hyp_61424 h_step_hyp_7972
  have h_mem_hyp_3654 : ∀ v, logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.core_arithmetic_nonempty_lem t y v] ≤ T :=
    fun v => abelian_heights_le_lem_328 h_finrank_lt_hyp_8 h_finrank_le_hyp_170 h_step_hyp_61424 (matrix_linear_exists_lem_288 v)
  have hHG : logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.G] ≤ T := abelian_heights_le_lem_328 h_finrank_lt_hyp_8 h_finrank_le_hyp_170 h_step_hyp_61424 hG
  have h_log_height_hyp_28 : ∀ f, logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.A f] ≤ T :=
    fun f => abelian_heights_le_lem_328 h_finrank_lt_hyp_8 h_finrank_le_hyp_170 h_step_hyp_61424 (hA f)
  have h_step_hyp_30206 : ∀ a, logHeight ![(1 : L), IsMvpolyPolyExistsPred176.s * t a] ≤ T :=
    fun a => (log_height_le_lem_112 (L' := L') _).trans (h_mem_hyp_3654 (Sum.inl a))
  have h_log_height_hyp_50 : logHeight ![(1 : L'), algebraMap L L' (θ : L)] ≤ T := by
    have core_arithmetic_eq_lem_15176 : ![(1 : L'), algebraMap L L' (θ : L)] = algebraMap L L' ∘ ![(1 : L), (θ : L)] := by
      funext i; fin_cases i <;> simp
    rw [core_arithmetic_eq_lem_15176, Arithmetic2.PolynomialRingsNs260.log_height_finrank_eq_lem_34]
    calc (finrank L L' : ℝ) * logHeight ![(1 : L), (θ : L)]
        = logHeight ![(1 : L), (θ : L)] * finrank ℚ L * finrank L L' / finrank ℚ L := by
          field_simp
      _ = logHeight ![(1 : L), (θ : L)] / finrank ℚ L * finrank ℚ L' := by
          rw [← IsPolyCoeffNatDegLePred6]; push_cast; ring
      _ ≤ T := by
          have h1 := h_step_hyp_7972
          have h2 : logHeight ![(1 : L), (θ : L)] / finrank ℚ L * finrank ℚ L' ≤
              C₀ * X * finrank ℚ L' :=
            mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
          have h3 : C₀ * X * finrank ℚ L' ≤ C₀' * X * d :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) h_step_hyp_61424)
              (by exact_mod_cast h_finrank_le_hyp_170) (Nat.cast_nonneg _) (mul_nonneg h_le_hyp_1294 h_step_hyp_61424)
          rw [hT]; linarith
  have h_mem_hyp_1782 : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
      w.valuation L' IsMvpolyPolyExistsPred176.G ≤ 1 := by
    intro q hq w hw
    obtain ⟨polynomial_rings_le_of_mvpoly_poly_lem_152, h_step_hyp_34514, -, h_step_hyp_12938⟩ := h_ideal_hyp_96 q hq
    obtain ⟨f₀, hf₀⟩ := (h_step_hyp_12938 w hw).2
    have hW : w.valuation L' (aeval (IsMvpolyPolyExistsPred176.core_arithmetic_nonempty_lem t y) (𝒞.W f₀)) ≤ 1 :=
      val_le_of_mvpoly_poly_lem_2 w _ _ fun v => by
        rcases v with a | j
        · exact (polynomial_rings_le_of_mvpoly_poly_lem_152 w hw).1 a
        · exact h_step_hyp_34514 j w hw
    have hmul : IsMvpolyPolyExistsPred176.G * IsMvpolyPolyExistsPred176.omega t y f₀ = aeval (IsMvpolyPolyExistsPred176.core_arithmetic_nonempty_lem t y) (𝒞.W f₀) := by
      rw [CoreArithmeticNs3828.omega]; field_simp
    rw [← hmul, map_mul, hf₀, mul_one] at hW
    exact hW
  have h_mem_hyp_3314 : ∀ a, ∀ q ∈ S, ∀ v : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ v.asIdeal →
      v.valuation L (IsMvpolyPolyExistsPred176.s * t a) ≤ 1 :=
    fun a q hq => val_le_of_prime_spectrum_ideal_lem_12 (hS q hq) fun w hw => ((h_ideal_hyp_96 q hq).1 w hw).1 a
  have hbc := (hC₂ L h_eq_hyp_5348).2 θ h_step_hyp_22226
  have hbc' := (hC₂ L' h_finrank_le_hyp_170).2 θ' h_mem_hyp_1162
  have hch := (hC₁ L h_eq_hyp_5348 (θ : L) h_step_hyp_22226).2
  have h_eq_hyp_3726 := (hC₁ L' h_finrank_le_hyp_170 (θ' : L') h_mem_hyp_1162).2
  obtain ⟨mvpoly_poly_eq_lem_1628, h_step_hyp_54798, h_step_hyp_58716, h_step_hyp_30774⟩ := abelian_heights_prop_of_prime_spectrum_padic_val_lem hS h_mem_hyp_1162 h_step_hyp_44858 hbc' h_eq_hyp_3726
    (algebraMap L L' (θ : L)) fun q hq w hw =>
      val_le_of_prime_spectrum_lem_26 (θ.isIntegral_coe.algebraMap) w
  choose artinGaloisDef_1328 prop_fld_2202 h_step_hyp_49450 h_step_hyp_1888 using fun a =>
    abelian_heights_prop_of_prime_spectrum_padic_val_lem hS h_step_hyp_22226 h_step_hyp_25792 hbc hch (IsMvpolyPolyExistsPred176.s * t a) (h_mem_hyp_3314 a)
  choose cH h_le_hyp_11060 h_step_hyp_56848 h_step_hyp_16840 using fun j =>
    abelian_heights_prop_of_prime_spectrum_padic_val_lem hS h_mem_hyp_1162 h_step_hyp_44858 hbc' h_eq_hyp_3726 (IsMvpolyPolyExistsPred176.core_arithmetic_nonempty_lem t y (Sum.inr j))
      fun q hq => (h_ideal_hyp_96 q hq).2.1 j
  obtain ⟨cG, polyCoeffSumDef_2, h_step_hyp_33670, h_step_hyp_15766⟩ := abelian_heights_prop_of_prime_spectrum_padic_val_lem hS h_mem_hyp_1162 h_step_hyp_44858 hbc' h_eq_hyp_3726 IsMvpolyPolyExistsPred176.G h_mem_hyp_1782
  choose coreArithmeticDef_2748 h_step_hyp_61688 h_step_hyp_4356 h_step_hyp_15800 using fun f =>
    abelian_heights_prop_of_prime_spectrum_padic_val_lem hS h_mem_hyp_1162 h_step_hyp_44858 hbc' h_eq_hyp_3726 (IsMvpolyPolyExistsPred176.A f) fun q hq => (h_ideal_hyp_96 q hq).2.2.1 f
  let r : wittSubspaceDef_858 𝒞 (finrank ℚ L) (finrank ℚ L') → ℚ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun k => (minpoly ℚ (θ : L)).coeff k)
      (Sum.elim (fun k => (minpoly ℚ (θ' : L')).coeff k) (Sum.elim mvpoly_poly_eq_lem_1628
        (Sum.elim (fun p => artinGaloisDef_1328 p.1 p.2) (Sum.elim (fun p => cH p.1 p.2)
          (Sum.elim cG (fun p => coreArithmeticDef_2748 p.1 p.2)))))))
  set B : ℝ := C₁' * (2 * T + 1) with hB
  have hB0 : 0 ≤ B := mul_nonneg h_le_hyp_9842 (by linarith)
  have hY : ∀ {h₁ h₂ : ℝ}, 0 ≤ h₁ → 0 ≤ h₂ → h₁ ≤ T → h₂ ≤ T → C₁ * (h₁ + h₂ + 1) ≤ B :=
    fun h_le_hyp_8158 h_le_hyp_11122 h_step_hyp_2864 h_step_hyp_34492 => abelian_heights_le_lem_546 (by linarith) (by linarith)
  have core_arithmetic_eq_lem_15176 : ∀ q ∈ S, ∀ i, padicValNat q (r i).den ≤ padicValNat q c₀ := by
    intro q hq i
    rcases i with _ | k | k | k | ⟨a, k⟩ | ⟨j, k⟩ | k | ⟨f, k⟩
    · simp [r]
    · simp [r, coeff_eq_lem_226]
    · simp [r, coeff_eq_lem_226]
    · exact h_step_hyp_58716 k q hq
    · exact h_step_hyp_49450 a k q hq
    · exact h_step_hyp_56848 j k q hq
    · exact h_step_hyp_33670 k q hq
    · exact h_step_hyp_4356 f k q hq
  have h_subset_hyp_210 : ∀ i, logHeight ![(1 : ℚ), r i] ≤ B := by
    intro i
    rcases i with _ | k | k | k | ⟨a, k⟩ | ⟨j, k⟩ | k | ⟨f, k⟩
    · simp only [r, Sum.elim_inl]
      rw [← logHeight₁_eq_logHeight, logHeight₁_one]; exact hB0
    · exact ((hC₁ L h_eq_hyp_5348 (θ : L) h_step_hyp_22226).1 k).trans (by
        have := hY (logHeight_nonneg _) (le_refl 0) h_log_height_hyp_52 val_fld_2864
        simpa using this)
    · exact ((hC₁ L' h_finrank_le_hyp_170 (θ' : L') h_mem_hyp_1162).1 k).trans (by
        have := hY (logHeight_nonneg _) (le_refl 0) h_log_height_hyp_66 val_fld_2864
        simpa using this)
    · exact (h_step_hyp_30774 k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) h_log_height_hyp_66 h_log_height_hyp_50)
    · exact (h_step_hyp_1888 a k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) h_log_height_hyp_52 (h_step_hyp_30206 a))
    · exact (h_step_hyp_16840 j k).trans
        (hY (logHeight_nonneg _) (logHeight_nonneg _) h_log_height_hyp_66 (h_mem_hyp_3654 (Sum.inr j)))
    · exact (h_step_hyp_15766 k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) h_log_height_hyp_66 hHG)
    · exact (h_step_hyp_15800 f k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) h_log_height_hyp_66 (h_log_height_hyp_28 f))
  obtain ⟨n, core_arithmetic_le_lem_1142, h_eq_hyp_8556, h_step_hyp_63368, hN⟩ := core_arithmetic_lt_lem_402 r S c₀ hS core_arithmetic_eq_lem_15176 B h_subset_hyp_210
  choose N log_le_fld_16 h_step_hyp_15680 using hN
  have h_le_hyp_12796 : N (Sum.inl ()) = n := by
    have h := log_le_fld_16 (Sum.inl ())
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast core_arithmetic_le_lem_1142.ne'
    simp only [r, Sum.elim_inl, div_eq_one_iff_eq hn'] at h
    exact_mod_cast h
  let ζ : SharpForm 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ :=
    Sum.elim (fun p => bif p.1 then 0 else N p.2) 0
  have hden : ζ (den false) = n := h_le_hyp_12796
  have h_step_hyp_46074 : ∀ i, (ζ (Sum.inl (false, i)) : ℚ) / (ζ (den false) : ℚ) = r i := fun i => by
    rw [hden]; exact_mod_cast log_le_fld_16 i
  have hcard : (Fintype.card (wittSubspaceDef_858 𝒞 (finrank ℚ L) (finrank ℚ L')) : ℝ) ≤ M := by
    have : Fintype.card (wittSubspaceDef_858 𝒞 (finrank ℚ L) (finrank ℚ L')) ≤ M := by
      simp only [wittSubspaceDef_858, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_unit, hM]
      have h1 := Nat.mul_le_mul_left (Fintype.card 𝒞.θ) h_eq_hyp_5348
      have h2 := Nat.mul_le_mul_left (Fintype.card 𝒞.η) h_finrank_le_hyp_170
      have h3 := Nat.mul_le_mul_left (Fintype.card 𝒞.Φ) h_finrank_le_hyp_170
      nlinarith
    exact_mod_cast this
  have h_card_le_hyp_212 : ((Fintype.card (wittSubspaceDef_858 𝒞 (finrank ℚ L) (finrank ℚ L')) : ℝ) + 1) * B ≤
      coreArithmeticDef_2528 * X := by
    have h_step_hyp_50432 : 2 * T + 1 ≤ (2 * d * C₀' + 1) * X := by
      rw [hT]; nlinarith
    have hBX : B ≤ C₁' * (2 * d * C₀' + 1) * X := by
      rw [hB, mul_assoc]; exact mul_le_mul_of_nonneg_left h_step_hyp_50432 h_le_hyp_9842
    calc _ ≤ ((M : ℝ) + 1) * (C₁' * (2 * d * C₀' + 1) * X) :=
          mul_le_mul (by linarith) hBX hB0 (by positivity)
      _ = ((M : ℝ) + 1) * (C₁' * (2 * d * C₀' + 1)) * X := by ring
      _ ≤ coreArithmeticDef_2528 * X := mul_le_mul_of_nonneg_right hconst h_step_hyp_61424
  refine ⟨ζ, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hden]; exact_mod_cast core_arithmetic_le_lem_1142
  · rw [h_step_hyp_5044]; exact finrank_eq_of_coeff_lem h_mem_hyp_1162 fun k => h_step_hyp_46074 _
  · rw [h_norm_hyp_162]; exact finrank_eq_of_coeff_lem h_step_hyp_22226 fun k => h_step_hyp_46074 _
  · rw [h_step_hyp_5044, h_norm_hyp_162]; exact artin_galois_prop_of_sum_lem_36 h_step_hyp_54798 fun k => h_step_hyp_46074 _
  · intro a; rw [h_norm_hyp_162]; exact artin_galois_prop_of_sum_lem_36 (prop_fld_2202 a) fun k => h_step_hyp_46074 _
  · intro j; rw [h_step_hyp_5044]; exact artin_galois_prop_of_sum_lem_36 (h_le_hyp_11060 j) fun k => h_step_hyp_46074 _
  · rw [h_step_hyp_5044]; exact artin_galois_prop_of_sum_lem_36 polyCoeffSumDef_2 fun k => h_step_hyp_46074 _
  · intro f; rw [h_step_hyp_5044]; exact artin_galois_prop_of_sum_lem_36 (h_step_hyp_61688 f) fun k => h_step_hyp_46074 _
  · intro q hq
    rw [hden]
    simpa [padicValInt] using h_eq_hyp_8556 q hq
  · rw [hden]; push_cast
    calc Real.log n ≤ _ * B := h_step_hyp_63368
      _ ≤ (Fintype.card (wittSubspaceDef_858 𝒞 (finrank ℚ L) (finrank ℚ L')) + 1) * B :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB0
      _ ≤ _ := h_card_le_hyp_212
  · intro l hl
    rcases l with ⟨c', i⟩ | l
    · simp only [absDef_4] at hl
      subst hl
      exact (h_step_hyp_15680 i).trans h_card_le_hyp_212
    · exact hl.elim

end Arithmetic2.AbelianHeights
