module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly220
public import Mathlib.Computability.Primrec.Basic

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField Height Module IsDedekindDomain

section Heights

variable {K : Type} [Field K] [NumberField K]

private lemma log_height_finrank_log_le_lem_40 (n : ℕ) :
    logHeight₁ (n : K) ≤ finrank ℚ K * Real.log n := by
  have hn : ((n : ℕ) : K) = ∑ _i ∈ Finset.range n, (1 : K) := by simp
  rw [hn]
  refine (logHeight₁_sum_le _ _).trans ?_
  simp [logHeight₁_one, totalWeight_eq_finrank]

private lemma log_height_finrank_log_le_lem_4 (c : ℤ) :
    logHeight₁ (c : K) ≤ finrank ℚ K * Real.log c.natAbs := by
  rcases Int.natAbs_eq c with h | h <;> rw [h] <;>
    simpa using log_height_finrank_log_le_lem_40 (K := K) c.natAbs

private lemma log_height_finrank_log_le_lem_34 {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

private lemma log_height_finrank_le_lem_16 (c : ℚ) :
    logHeight₁ (c : K) ≤ 2 * finrank ℚ K * logHeight₁ c := by
  have hc : (c : K) = (c.num : K) * ((c.den : ℤ) : K)⁻¹ := by
    rw [Rat.cast_def]; push_cast; ring
  rw [hc]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv]
  have h1 := log_height_finrank_log_le_lem_4 (K := K) c.num
  have h2 := log_height_finrank_log_le_lem_4 (K := K) (c.den : ℤ)
  have hm := Rat.logHeight₁_eq_log_max c
  have hnum : Real.log (c.num.natAbs : ℝ) ≤ logHeight₁ c := by
    rw [hm]; exact log_height_finrank_log_le_lem_34 (le_max_left _ _)
  have hden : Real.log ((c.den : ℤ).natAbs : ℝ) ≤ logHeight₁ c := by
    rw [hm, Int.natAbs_natCast]; exact log_height_finrank_log_le_lem_34 (le_max_right _ _)
  have hw : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hnum hw, mul_le_mul_of_nonneg_left hden hw]

private lemma mvpoly_poly_log_height_le_lem_4 (p : Polynomial ℚ) (θ : K) :
    logHeight₁ (Polynomial.aeval θ p) ≤ finrank ℚ K * Real.log (p.natDegree + 1) +
      ∑ i ∈ Finset.range (p.natDegree + 1),
        (2 * finrank ℚ K * logHeight₁ (p.coeff i) + i * logHeight₁ θ) := by
  rw [Polynomial.aeval_eq_sum_range]
  refine (logHeight₁_sum_le _ _).trans ?_
  rw [totalWeight_eq_finrank, Finset.card_range]
  push_cast
  gcongr with i hi
  rw [Algebra.smul_def, eq_ratCast]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_pow]
  gcongr
  exact log_height_finrank_le_lem_16 _

private lemma mvpoly_poly_log_height_le_lem {ι : Type} [Fintype ι] (P : MvPolynomial ι ℤ) (x : ι → K)
    (B : ℝ) (hx : ∀ i, logHeight₁ (x i) ≤ B) :
    logHeight₁ (MvPolynomial.aeval x P) ≤ finrank ℚ K * (Real.log P.support.card +
      ∑ m ∈ P.support, Real.log (P.coeff m).natAbs) +
      (∑ m ∈ P.support, ∑ i, (m i : ℝ)) * B := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  have key : ∀ m ∈ P.support, logHeight₁ (algebraMap ℤ K (P.coeff m) * ∏ i, x i ^ m i) ≤
      finrank ℚ K * Real.log (P.coeff m).natAbs + (∑ i, (m i : ℝ)) * B := by
    intro m _
    refine (logHeight₁_mul_le _ _).trans (add_le_add ?_ ?_)
    · rw [eq_intCast]; exact log_height_finrank_log_le_lem_4 _
    · refine (logHeight₁_prod_le _ _).trans ?_
      rw [Finset.sum_mul]
      gcongr with i
      rw [logHeight₁_pow]
      exact mul_le_mul_of_nonneg_left (hx i) (Nat.cast_nonneg _)
  have hsum := Finset.sum_le_sum key
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul] at hsum
  have := logHeight₁_sum_le (K := K) P.support
    (fun m => algebraMap ℤ K (P.coeff m) * ∏ i, x i ^ m i)
  rw [totalWeight_eq_finrank] at this
  linarith

private lemma log_height_finrank_le_lem_24 {β : K} {B : ℝ}
    (h : logHeight ![(1 : K), β] / finrank ℚ K ≤ B) : logHeight₁ β ≤ finrank ℚ K * B := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]
  have hpos : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rwa [div_le_iff₀ hpos, mul_comm] at h

end Heights

section Primes

private lemma log_sum_ne_lem {N : ℕ} (hN : N ≠ 0) :
    ∑ q ∈ N.primeFactors, Real.log q ≤ Real.log N := by
  calc ∑ q ∈ N.primeFactors, Real.log q = Real.log ((∏ q ∈ N.primeFactors, q : ℕ) : ℝ) := by
        push_cast
        rw [Real.log_prod]
        intro q hq
        exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
    _ ≤ Real.log N :=
        log_height_finrank_log_le_lem_34 (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd _))

private lemma sum_le_lem_484 {s t : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) :
    ∑ q ∈ s ∪ t, f q ≤ ∑ q ∈ s, f q + ∑ q ∈ t, f q := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun q _ => hf q)

private lemma sum_le_lem_692 {α : Type} (s : Finset α)
    (F : α → Finset ℕ) {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) :
    ∑ q ∈ s.biUnion F, f q ≤ ∑ a ∈ s, ∑ q ∈ F a, f q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [sum_le_lem_484 (s := F a) (t := s.biUnion F) hf]

variable {K : Type} [Field K] [NumberField K]

private def abelianHeightsDef_718 (β : K) : Finset ℕ := (Algebra.natDenominator β).primeFactors

private lemma abelian_heights_ne_zero_lem_146 (β : K) : Algebra.natDenominator β ≠ 0 := by
  obtain ⟨n, hn, -, hint⟩ := NumberField.exists_nat_le_mulHeight₁ β
  rw [← nsmul_eq_mul, ← Algebra.natDenominator_dvd_iff] at hint
  intro h
  rw [h] at hint
  exact hn (Nat.eq_zero_of_zero_dvd hint)

private lemma log_height_log_sum_le_lem_6 (β : K) :
    ∑ q ∈ abelianHeightsDef_718 β, Real.log q ≤ logHeight₁ β := by
  have h0 := abelian_heights_ne_zero_lem_146 β
  refine (log_sum_ne_lem h0).trans ?_
  rw [logHeight₁_eq_log_mulHeight₁]
  exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0)
    (natDenominator_le_mulHeight₁ β)

omit [NumberField K] in
private lemma ideal_prop_of_prime_spectrum_lem_10 (w : HeightOneSpectrum (𝓞 K)) {q m : ℕ} (hq : q.Prime)
    (hqm : ¬ q ∣ m) (hw : (q : 𝓞 K) ∈ w.asIdeal) : (m : 𝓞 K) ∉ w.asIdeal := by
  intro hm
  have hcop : IsCoprime (q : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hq).2 hqm)
  obtain ⟨a, b, hab⟩ := hcop
  have h1 : (a : 𝓞 K) * q + b * m = 1 := by
    have := congrArg (Int.cast : ℤ → 𝓞 K) hab
    push_cast at this
    exact this
  have : (1 : 𝓞 K) ∈ w.asIdeal := h1 ▸ w.asIdeal.add_mem (w.asIdeal.mul_mem_left _ hw)
    (w.asIdeal.mul_mem_left _ hm)
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 this)

private lemma val_le_of_prime_spectrum_ideal_lem_10 (w : HeightOneSpectrum (𝓞 K)) {q m : ℕ}
    {β : K} (hq : q.Prime) (hqm : ¬ q ∣ m) (hw : (q : 𝓞 K) ∈ w.asIdeal)
    (hint : IsIntegral ℤ ((m : K) * β)) : w.valuation K β ≤ 1 := by
  have h1 : w.valuation K ((m : K) * β) ≤ 1 := by
    have : (m : K) * β = algebraMap (𝓞 K) K (⟨(m : K) * β, hint⟩ : 𝓞 K) := rfl
    rw [this]
    exact w.valuation_le_one _
  have h2 : w.valuation K (m : K) = 1 := by
    have : (m : K) = algebraMap (𝓞 K) K (m : 𝓞 K) := by simp
    rw [this]
    exact w.valuation_eq_one_iff_notMem.2 (ideal_prop_of_prime_spectrum_lem_10 w hq hqm hw)
  rwa [map_mul, h2, one_mul] at h1

private lemma val_le_of_prime_spectrum_ideal_lem_14 (w : HeightOneSpectrum (𝓞 K)) {q : ℕ} {β : K}
    (hq : q.Prime) (hw : (q : 𝓞 K) ∈ w.asIdeal) (h_mem_hyp_2486 : q ∉ abelianHeightsDef_718 β) :
    w.valuation K β ≤ 1 := by
  refine val_le_of_prime_spectrum_ideal_lem_10 w hq (m := Algebra.natDenominator β) ?_ hw ?_
  · exact fun h => h_mem_hyp_2486 (Nat.mem_primeFactors.2 ⟨hq, h, abelian_heights_ne_zero_lem_146 β⟩)
  · rw [← nsmul_eq_mul]; exact Algebra.isIntegral_natDenominator_smul β

private lemma val_le_of_prime_spectrum_ideal_lem {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (w : HeightOneSpectrum (𝓞 L')) {q : ℕ} {β : L}
    (hq : q.Prime) (hw : (q : 𝓞 L') ∈ w.asIdeal) (h_mem_hyp_2486 : q ∉ abelianHeightsDef_718 β) :
    w.valuation L' (algebraMap L L' β) ≤ 1 := by
  refine val_le_of_prime_spectrum_ideal_lem_10 w hq (m := Algebra.natDenominator β) ?_ hw ?_
  · exact fun h => h_mem_hyp_2486 (Nat.mem_primeFactors.2 ⟨hq, h, abelian_heights_ne_zero_lem_146 β⟩)
  · have hint := Algebra.isIntegral_natDenominator_smul β
    rw [nsmul_eq_mul] at hint
    have := hint.map (algebraMap L L').toIntAlgHom
    simpa using this

private lemma val_eq_of_prime_spectrum_lem_64 (w : HeightOneSpectrum (𝓞 K)) {β : K} (hβ : β ≠ 0)
    (h1 : w.valuation K β ≤ 1) (h2 : w.valuation K β⁻¹ ≤ 1) : w.valuation K β = 1 := by
  rw [map_inv₀] at h2
  have hpos : 0 < w.valuation K β := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hβ
  exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

end Primes

section Bounds

private lemma poly_log_height_finrank_le_lem {L : Type} [Field L] [NumberField L] {θ : L} {d : ℕ}
    {B MatrixLinearNs2072 : ℝ} (hd : finrank ℚ L ≤ d) (hθ : logHeight₁ θ ≤ B)
    (hc : ∀ k, logHeight₁ ((minpoly ℚ θ).coeff k) ≤ MatrixLinearNs2072) (hB : 0 ≤ B) (hBc : 0 ≤ MatrixLinearNs2072) :
    logHeight₁ (Polynomial.aeval θ (Polynomial.derivative (minpoly ℚ θ))) ≤
      finrank ℚ L * Real.log (d + 1) +
        (d + 1) * (2 * finrank ℚ L * (MatrixLinearNs2072 + Real.log (d + 1)) + d * B) := by
  set p := Polynomial.derivative (minpoly ℚ θ) with hp
  have hN : p.natDegree ≤ d :=
    (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans
      ((minpoly.natDegree_le θ).trans hd))
  have hw : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have diff_on_diff_exists_lem_8 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
  refine (mvpoly_poly_log_height_le_lem_4 p θ).trans ?_
  have hN' : (p.natDegree : ℝ) ≤ d := by exact_mod_cast hN
  have h_abs_hyp_36 : ∀ i ∈ Finset.range (p.natDegree + 1),
      2 * (finrank ℚ L : ℝ) * logHeight₁ (p.coeff i) + i * logHeight₁ θ ≤
        2 * finrank ℚ L * (MatrixLinearNs2072 + Real.log (d + 1)) + d * B := by
    intro i hi
    have hi' : (i : ℝ) ≤ d := by
      have := Finset.mem_range.1 hi
      exact_mod_cast (Nat.lt_succ_iff.1 this).trans hN
    have hcoeff : logHeight₁ (p.coeff i) ≤ MatrixLinearNs2072 + Real.log (d + 1) := by
      rw [hp, Polynomial.coeff_derivative]
      refine (logHeight₁_mul_le _ _).trans (add_le_add (hc _) ?_)
      have h1 := log_height_finrank_log_le_lem_40 (K := ℚ) (i + 1)
      rw [Module.finrank_self, Nat.cast_one, one_mul] at h1
      push_cast at h1
      exact h1.trans (Real.log_le_log (by positivity) (by linarith))
    have h_step_hyp_27092 : (i : ℝ) * logHeight₁ θ ≤ d * B :=
      mul_le_mul hi' hθ (zero_le_logHeight₁ θ) core_arithmetic_exists_lem_828
    nlinarith [mul_le_mul_of_nonneg_left hcoeff (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ L)]
  have hsum := Finset.sum_le_sum h_abs_hyp_36
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hτ : 0 ≤ 2 * (finrank ℚ L : ℝ) * (MatrixLinearNs2072 + Real.log (d + 1)) + d * B := by positivity
  have h1 : (finrank ℚ L : ℝ) * Real.log (p.natDegree + 1) ≤ finrank ℚ L * Real.log (d + 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hw
  have h2 : ((p.natDegree + 1 : ℕ) : ℝ) * (2 * (finrank ℚ L : ℝ) * (MatrixLinearNs2072 + Real.log (d + 1)) + d * B)
      ≤ (d + 1) * (2 * finrank ℚ L * (MatrixLinearNs2072 + Real.log (d + 1)) + d * B) :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith) hτ
  linarith

private lemma abelian_heights_le_lem_544 {w d T P C' matrixLinearDef_900 : ℝ} (hw : 0 ≤ w) (h_deriv_hyp_20 : w ≤ d) (hT : 1 ≤ T)
    (hP : 0 ≤ P) (hC' : 0 ≤ C') (hlg : 0 ≤ matrixLinearDef_900) :
    w * matrixLinearDef_900 + (d + 1) * (2 * w * (C' * (w * (P * T) + 1) + matrixLinearDef_900) + d * (w * (P * T))) ≤
      w * ((matrixLinearDef_900 + (d + 1) * (2 * (C' * (d * P + 1) + matrixLinearDef_900) + d * P)) * T) := by
  have hd : 0 ≤ d := hw.trans h_deriv_hyp_20
  have h_step_hyp_50318 : 0 ≤ P * T := mul_nonneg hP (by linarith)
  have e1 : w * matrixLinearDef_900 ≤ w * (matrixLinearDef_900 * T) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hlg hT) hw
  have e2 : C' * (w * (P * T) + 1) ≤ C' * ((d * P + 1) * T) := by
    refine mul_le_mul_of_nonneg_left ?_ hC'
    have := mul_le_mul_of_nonneg_right h_deriv_hyp_20 h_step_hyp_50318
    linarith
  have matrix_linear_eq_lem_9940 : 2 * w * (C' * (w * (P * T) + 1) + matrixLinearDef_900) ≤ 2 * w * (C' * ((d * P + 1) * T) + matrixLinearDef_900 * T) :=
    mul_le_mul_of_nonneg_left (add_le_add e2 (le_mul_of_one_le_right hlg hT)) (by linarith)
  have matrix_linear_eq_lem_662 := mul_le_mul_of_nonneg_left (add_le_add_left matrix_linear_eq_lem_9940 (d * (w * (P * T))))
    (by linarith : (0 : ℝ) ≤ d + 1)
  have matrix_linear_eq_lem_8308 : w * (matrixLinearDef_900 * T) + (d + 1) * (d * (w * (P * T)) + 2 * w * (C' * ((d * P + 1) * T) +
      matrixLinearDef_900 * T)) = w * ((matrixLinearDef_900 + (d + 1) * (2 * (C' * (d * P + 1) + matrixLinearDef_900) + d * P)) * T) := by ring
  have core_arithmetic_eq_lem_18972 : (d + 1) * (2 * w * (C' * (w * (P * T) + 1) + matrixLinearDef_900) + d * (w * (P * T))) =
      (d + 1) * (d * (w * (P * T)) + 2 * w * (C' * (w * (P * T) + 1) + matrixLinearDef_900)) := by ring
  linarith

private lemma abelian_heights_le_lem_200 {w K1 K2 P T B : ℝ} (hw : 0 ≤ w) (hK1 : 0 ≤ K1) (hT : 1 ≤ T)
    (hB : K1 + K2 * P ≤ B) : w * K1 + K2 * (w * (P * T)) ≤ w * (B * T) := by
  have h1 : w * K1 ≤ w * K1 * T := le_mul_of_one_le_right (mul_nonneg hw hK1) hT
  have h2 : w * T * (K1 + K2 * P) ≤ w * T * B :=
    mul_le_mul_of_nonneg_left hB (mul_nonneg hw (by linarith))
  linarith

private lemma abelian_heights_le_lem_566 {ln P T A w w' d N : ℝ} (hln : ln ≤ P * T) (h_le_hyp_1160 : 0 ≤ A * T)
    (hw' : w' ≤ d) (hw : w ≤ d) (hN : 0 ≤ N) :
    ln + N * (w' * (A * T)) + 2 * (w * (A * T)) ≤ (P + d * A * (N + 2)) * T := by
  have t1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw' h_le_hyp_1160) hN
  have t2 := mul_le_mul_of_nonneg_right hw h_le_hyp_1160
  linarith

end Bounds

private def abelianHeightsDef_286 (N : ℕ) : ℕ := (N + 1) ^ (2 * N)

private def abelianHeightsDef_414 (N : ℕ) : ℕ := abelianHeightsDef_286 N * (1 + N + N * N)

private def abelianHeightsDef_290 (c N : ℕ) : ℕ :=
  (N + 1) + (N + 1) * (2 * (c * (N * N + 1) + (N + 1)) + N * N)

private def abelianHeightsDef_450 (c N : ℕ) : ℕ := N + abelianHeightsDef_414 N + abelianHeightsDef_290 c N

private def abelianHeightsDef_166 (c N : ℕ) : ℕ := N + N * abelianHeightsDef_450 c N * (3 * N + 6)

private lemma abelian_heights_eq_lem_408 : Primrec fun x : ℕ × ℕ => abelianHeightsDef_166 x.1 x.2 := by
  have add {f g : ℕ × ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x + g x :=
    Primrec.nat_add.comp hf hg
  have mul {f g : ℕ × ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x * g x :=
    Primrec.nat_mul.comp hf hg
  have hN : Primrec fun x : ℕ × ℕ => x.2 := Primrec.snd
  have hk (k : ℕ) : Primrec fun _ : ℕ × ℕ => k := Primrec.const k
  have hS : Primrec fun x : ℕ × ℕ => abelianHeightsDef_286 x.2 :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (add hN (hk 1)) (mul (hk 2) hN)
  have hNN : Primrec fun x : ℕ × ℕ => x.2 * x.2 := mul hN hN
  have hN1 : Primrec fun x : ℕ × ℕ => x.2 + 1 := add hN (hk 1)
  have hD : Primrec fun x : ℕ × ℕ => abelianHeightsDef_290 x.1 x.2 :=
    add hN1 (mul hN1 (add (mul (hk 2) (add (mul Primrec.fst (add hNN (hk 1))) hN1)) hNN))
  have hA : Primrec fun x : ℕ × ℕ => abelianHeightsDef_450 x.1 x.2 :=
    add (add hN (mul hS (add (add (hk 1) hN) hNN))) hD
  exact add hN (mul (mul hN hA) (add (mul (hk 3) hN) (hk 6)))

private lemma computable_eq_lem_1024 {G : ℕ → ℕ} (hG : Computable G) :
    Computable fun N => abelianHeightsDef_166 (G N) N :=
  abelian_heights_eq_lem_408.to_comp.comp (Computable.pair hG Computable.id)

private lemma card_supp_le_of_mvpoly_poly_lem_38 {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) {N : ℕ}
    (h : P.totalDegree ≤ N) : P.support.card ≤ (N + 1) ^ Fintype.card σ := by
  classical
  have hle : ∀ m ∈ P.support, ∀ i, m i ≤ N := fun m hm i =>
    (MvPolynomial.le_degreeOf_of_mem_support i hm).trans
      ((MvPolynomial.degreeOf_le_totalDegree P i).trans h)
  calc P.support.card ≤ (Finset.univ : Finset (σ → Fin (N + 1))).card := by
        refine Finset.card_le_card_of_injOn
          (fun m i => (⟨min (m i) N, by omega⟩ : Fin (N + 1))) (fun _ _ => Finset.mem_univ _) ?_
        intro m hm m' hm' heq
        ext i
        have h1 := hle m (Finset.mem_coe.1 hm) i
        have h2 := hle m' (Finset.mem_coe.1 hm') i
        have h3 := congrArg Fin.val (congrFun heq i)
        simp only at h3
        omega
    _ = (N + 1) ^ Fintype.card σ := by simp

private lemma log_card_le_of_mvpoly_poly_lem {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) {N : ℕ}
    (hσ : Fintype.card σ ≤ 2 * N) (IsPolyCoeffNatDegLePred6 : P.totalDegree ≤ N) (matrix_linear_eq_lem_10524 : ∀ a, |P.coeff a| ≤ N) :
    Real.log P.support.card + ∑ m ∈ P.support, Real.log (P.coeff m).natAbs +
      (∑ m ∈ P.support, ∑ i, (m i : ℝ)) * N ≤ (abelianHeightsDef_414 N : ℝ) := by
  have hS : (P.support.card : ℝ) ≤ abelianHeightsDef_286 N := by
    exact_mod_cast (card_supp_le_of_mvpoly_poly_lem_38 P IsPolyCoeffNatDegLePred6).trans
      (Nat.pow_le_pow_right (Nat.succ_pos N) hσ)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : Real.log P.support.card ≤ P.support.card := Real.log_le_self (Nat.cast_nonneg _)
  have h2 : ∑ m ∈ P.support, Real.log (P.coeff m).natAbs ≤ P.support.card * (N : ℝ) := by
    refine (Finset.sum_le_card_nsmul _ _ (N : ℝ) fun m _ => ?_).trans (nsmul_eq_mul _ _).le
    have hc : ((P.coeff m).natAbs : ℤ) ≤ N := by rw [Int.natCast_natAbs]; exact matrix_linear_eq_lem_10524 m
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast hc)
  have h3 : ∑ m ∈ P.support, ∑ i, (m i : ℝ) ≤ P.support.card * (N : ℝ) := by
    refine (Finset.sum_le_card_nsmul _ _ (N : ℝ) fun m hm => ?_).trans (nsmul_eq_mul _ _).le
    have hd := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)] at hd
    exact_mod_cast hd.trans IsPolyCoeffNatDegLePred6
  have h_eq_hyp_9622 := mul_le_mul_of_nonneg_right h3 hN
  have h4 : (P.support.card : ℝ) * N ≤ abelianHeightsDef_286 N * N := mul_le_mul_of_nonneg_right hS hN
  have h5 : (P.support.card : ℝ) * N * N ≤ abelianHeightsDef_286 N * N * N :=
    mul_le_mul_of_nonneg_right h4 hN
  have hF : (abelianHeightsDef_414 N : ℝ) = abelianHeightsDef_286 N * (1 + N + N * N) := by
    simp only [abelianHeightsDef_414]; push_cast; ring
  rw [hF]
  nlinarith

theorem abelian_heights_eq_lem_1532 : IsWittSubspaceEqPred42 := by
  rintro ⟨G, h_cont_hyp_150, h_le_hyp_9776⟩
  refine ⟨fun N => abelianHeightsDef_166 (G N) N, computable_eq_lem_1024 h_cont_hyp_150, ?_⟩
  intro 𝒞 N g d combinatoricsGraphDef_198 C₀ a₀ α hsize h_le_hyp_7400 h_le_hyp_7720 hKN h_step_hyp_10882
  obtain ⟨-, -, -, -, -, -, h_le_hyp_7372, h_le_hyp_1516, h_nat_deg_lt_hyp_10, -, -, -, h_le_hyp_8788, -, -⟩ := hsize
  have h_eq_hyp_7304 := h_le_hyp_9776 N d h_le_hyp_7720
  set P : ℝ := (N : ℝ) with h_step_hyp_50862
  set C' : ℝ := (G N : ℝ) with h_step_hyp_56450
  have hP : 0 ≤ P := Nat.cast_nonneg N
  have h_le_hyp_5246 : (C₀ : ℝ) ≤ P := by rw [h_step_hyp_50862]; exact_mod_cast h_step_hyp_10882
  have hC' : 0 ≤ C' := Nat.cast_nonneg _
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_le_hyp_2468 : (d : ℝ) ≤ N := by exact_mod_cast h_le_hyp_7720
  have hlg : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith only [core_arithmetic_exists_lem_828])
  have hK1 : ∀ f, 0 ≤ Real.log (𝒞.W f).support.card +
      ∑ m ∈ (𝒞.W f).support, Real.log ((𝒞.W f).coeff m).natAbs := fun f =>
    add_nonneg (Real.log_natCast_nonneg _) (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
  set h_step_hyp_42634 : ℝ := (abelianHeightsDef_414 N : ℝ) with h_step_hyp_38582
  have h_step_hyp_17780 : ∀ f, (Real.log (𝒞.W f).support.card +
      ∑ m ∈ (𝒞.W f).support, Real.log ((𝒞.W f).coeff m).natAbs) +
      (∑ m ∈ (𝒞.W f).support, ∑ i, (m i : ℝ)) * P ≤ h_step_hyp_42634 := fun f =>
    log_card_le_of_mvpoly_poly_lem (𝒞.W f) (by rw [Fintype.card_sum]; omega) (h_le_hyp_8788 f).1 (h_le_hyp_8788 f).2
  set MatrixLinearNs2194 : ℝ := Real.log ((d : ℝ) + 1) +
      (d + 1) * (2 * (C' * (d * P + 1) + Real.log ((d : ℝ) + 1)) + d * P) with h_step_hyp_21300
  have h_le_hyp_3976 : MatrixLinearNs2194 ≤ abelianHeightsDef_290 (G N) N := by
    have hl : Real.log ((d : ℝ) + 1) ≤ N + 1 :=
      (Real.log_le_self (by linarith only [core_arithmetic_exists_lem_828])).trans (by linarith only [h_le_hyp_2468])
    simp only [h_step_hyp_21300, h_step_hyp_50862, h_step_hyp_56450, abelianHeightsDef_290]
    push_cast
    gcongr
  set A : ℝ := (abelianHeightsDef_450 (G N) N : ℝ) with h_step_hyp_60346
  have h_step_hyp_9766 : A = P + h_step_hyp_42634 + (abelianHeightsDef_290 (G N) N : ℝ) := by
    simp only [h_step_hyp_60346, abelianHeightsDef_450, h_step_hyp_50862, h_step_hyp_38582]; push_cast; ring
  have h_le_hyp_7178 : 0 ≤ h_step_hyp_42634 := Nat.cast_nonneg _
  have h_le_hyp_15240 : (0 : ℝ) ≤ abelianHeightsDef_290 (G N) N := Nat.cast_nonneg _
  have h_step_hyp_15192 : P ≤ A := by rw [h_step_hyp_9766]; linarith only [h_le_hyp_7178, h_le_hyp_15240]
  have h_le_hyp_4964 : h_step_hyp_42634 ≤ A := by rw [h_step_hyp_9766]; linarith only [hP, h_le_hyp_15240]
  have h_le_hyp_15056 : MatrixLinearNs2194 ≤ A := by rw [h_step_hyp_9766]; linarith only [hP, h_le_hyp_7178, h_le_hyp_3976]
  have hA : 0 ≤ A := hP.trans h_step_hyp_15192
  have hcard : (Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) : ℝ) + 2 ≤ 3 * N + 6 := by
    have : Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) + 2 ≤ 3 * N + 6 := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    exact_mod_cast this
  have hconst : P + d * A * (Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) + 2) ≤
      (abelianHeightsDef_166 (G N) N : ℝ) := by
    have e : (abelianHeightsDef_166 (G N) N : ℝ) = P + N * A * (3 * N + 6) := by
      simp only [abelianHeightsDef_166, h_step_hyp_50862, h_step_hyp_60346]; push_cast; ring
    rw [e]
    linarith only [mul_le_mul (mul_le_mul_of_nonneg_right h_le_hyp_2468 hA) hcard (by positivity)
      (by positivity)]
  intro L L' _ _ _ _ _ t y D n h_step_hyp_58940 hvalid hbdd h_step_hyp_16906 h_step_hyp_7972 hx hG hn h_card_le_hyp_258
  beta_reduce
  classical
  have matrix_eq_zero_lem_168 : 0 ≤ logHeightFinrankDef_4 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  generalize h_step_hyp_60652 : logHeightFinrankDef_4 t + 1 = T at *
  have hT : 1 ≤ T := by linarith only [matrix_eq_zero_lem_168, h_step_hyp_60652]
  have val_fld_2864 : 0 ≤ T := by linarith only [hT]
  have h_le_hyp_1160 : 0 ≤ A * T := mul_nonneg hA val_fld_2864
  have h_step_hyp_50318 : 0 ≤ P * T := mul_nonneg hP val_fld_2864
  have h_finrank_le_hyp_32 : finrank ℚ L' ≤ d := h_step_hyp_58940.1
  have h_finrank_le_hyp_36 : finrank ℚ L ≤ finrank ℚ L' := by
    rw [← Module.finrank_mul_finrank ℚ L L']
    exact Nat.le_mul_of_pos_right _ finrank_pos
  have h_deriv_hyp_20 : finrank ℚ L ≤ d := h_finrank_le_hyp_36.trans h_finrank_le_hyp_32
  have h_finrank_le_hyp_14 : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast h_finrank_le_hyp_32
  have hwr : (finrank ℚ L : ℝ) ≤ d := by exact_mod_cast h_deriv_hyp_20
  have hw' : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
  have hw : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have h_le_hyp_1434 : C₀ * T ≤ P * T := mul_le_mul_of_nonneg_right h_le_hyp_5246 val_fld_2864
  have h_finrank_le_hyp_70 : (finrank ℚ L' : ℝ) * (P * T) ≤ finrank ℚ L' * (A * T) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_hyp_15192 val_fld_2864) hw'
  have hxH : ∀ v, logHeight₁ (D.core_arithmetic_nonempty_lem t y v) ≤ finrank ℚ L' * (P * T) := fun v =>
    log_height_finrank_le_lem_24 ((hx v).trans h_le_hyp_1434)
  have hGH : logHeight₁ D.G ≤ finrank ℚ L' * (P * T) := log_height_finrank_le_lem_24 (hG.trans h_le_hyp_1434)
  have h_log_height_finrank_le_hyp_6 : logHeight₁ D.mvpolyPolyDef_720 ≤ finrank ℚ L * (P * T) :=
    log_height_finrank_le_lem_24 (h_step_hyp_7972.trans h_le_hyp_1434)
  have h_log_height_hyp_58 : ∀ f, logHeight₁ (MvPolynomial.aeval (D.core_arithmetic_nonempty_lem t y) (𝒞.W f)) ≤
      finrank ℚ L' * (A * T) := fun f =>
    (mvpoly_poly_log_height_le_lem (𝒞.W f) (D.core_arithmetic_nonempty_lem t y) _ hxH).trans
      (abelian_heights_le_lem_200 hw' (hK1 f) hT ((h_step_hyp_17780 f).trans h_le_hyp_4964))
  have h_step_hyp_40776 : ∀ k, logHeight₁ ((minpoly ℚ D.mvpolyPolyDef_720).coeff k) ≤
      C' * (finrank ℚ L * (P * T) + 1) := by
    intro k
    have h := (h_eq_hyp_7304 L h_deriv_hyp_20 D.mvpolyPolyDef_720 hvalid.2.1).1 k
    rw [logHeight_swap, ← logHeight₁_eq_logHeight, logHeight_swap,
      ← logHeight₁_eq_logHeight] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [h_log_height_finrank_le_hyp_6]) hC')
  have h_log_height_hyp_44 : logHeight₁ (Polynomial.aeval D.mvpolyPolyDef_720 (Polynomial.derivative (minpoly ℚ D.mvpolyPolyDef_720))) ≤
      finrank ℚ L * (A * T) := by
    have h := (poly_log_height_finrank_le_lem h_deriv_hyp_20 h_log_height_finrank_le_hyp_6 h_step_hyp_40776 (mul_nonneg hw h_step_hyp_50318)
      (mul_nonneg hC' (add_nonneg (mul_nonneg hw h_step_hyp_50318) zero_le_one))).trans
      (abelian_heights_le_lem_544 hw hwr hT hP hC' hlg)
    rw [← h_step_hyp_21300] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_le_hyp_15056 val_fld_2864) hw)
  have h_poly_hyp_90 : Polynomial.aeval D.mvpolyPolyDef_720 (Polynomial.derivative (minpoly ℚ D.mvpolyPolyDef_720)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable ℚ D.mvpolyPolyDef_720).aeval_derivative_ne_zero (minpoly.aeval ℚ D.mvpolyPolyDef_720)
  have h_ne_zero_hyp_1506 : D.G ≠ 0 := hvalid.2.2.2.1
  have hx0 : D.core_arithmetic_nonempty_lem t y (Sum.inl a₀) ≠ 0 := by
    have h : D.core_arithmetic_nonempty_lem t y (Sum.inl a₀) = algebraMap L L' (D.s * t a₀) := rfl
    rw [h]
    exact (map_ne_zero _).2 (mul_ne_zero hvalid.2.2.1 h_step_hyp_58940.2.2.2.2.1)
  obtain ⟨f₀, h_prod_ne_zero_hyp_6⟩ : ∃ f₀, MvPolynomial.aeval (D.core_arithmetic_nonempty_lem t y) (𝒞.W f₀) ≠ 0 := by
    let φ : L' →+* ℂ := (IsAlgClosed.lift : L' →ₐ[ℚ] ℂ).toRingHom
    obtain ⟨⟨f₀, hf₀⟩, -⟩ := hbdd.2.2.2.2.2.1 φ
    refine ⟨f₀, fun h => ?_⟩
    have h1 : D.omega t y f₀ = MvPolynomial.aeval (D.core_arithmetic_nonempty_lem t y) (𝒞.W f₀) / D.G := rfl
    rw [h, zero_div] at h1
    rw [h1, map_zero, norm_zero] at hf₀
    exact absurd hf₀ (not_le.2 (Real.exp_pos _))
  let e : Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ) → L' :=
    Sum.elim ![D.G, D.G⁻¹, (D.core_arithmetic_nonempty_lem t y (Sum.inl a₀))⁻¹,
      (MvPolynomial.aeval (D.core_arithmetic_nonempty_lem t y) (𝒞.W f₀))⁻¹]
      (Sum.elim (D.core_arithmetic_nonempty_lem t y) fun f => MvPolynomial.aeval (D.core_arithmetic_nonempty_lem t y) (𝒞.W f))
  let e₂ : Fin 2 → L := ![Polynomial.aeval D.mvpolyPolyDef_720 (Polynomial.derivative (minpoly ℚ D.mvpolyPolyDef_720)),
    (Polynomial.aeval D.mvpolyPolyDef_720 (Polynomial.derivative (minpoly ℚ D.mvpolyPolyDef_720)))⁻¹]
  have heH : ∀ i, logHeight₁ (e i) ≤ finrank ℚ L' * (A * T) := by
    rintro (i | (v | f))
    · fin_cases i
      · exact hGH.trans h_finrank_le_hyp_70
      · exact (logHeight₁_inv D.G).le.trans (hGH.trans h_finrank_le_hyp_70)
      · exact (logHeight₁_inv _).le.trans ((hxH _).trans h_finrank_le_hyp_70)
      · exact (logHeight₁_inv _).le.trans (h_log_height_hyp_58 f₀)
    · exact (hxH v).trans h_finrank_le_hyp_70
    · exact h_log_height_hyp_58 f
  have h_log_height_hyp_34 : ∀ i, logHeight₁ (e₂ i) ≤ finrank ℚ L * (A * T) := by
    intro i
    fin_cases i
    · exact h_log_height_hyp_44
    · exact (logHeight₁_inv _).le.trans h_log_height_hyp_44
  refine ⟨(n.natAbs.primeFactors ∪ Finset.univ.biUnion fun i => abelianHeightsDef_718 (e i)) ∪
    Finset.univ.biUnion fun i => abelianHeightsDef_718 (e₂ i), ?_, ?_, ?_⟩
  · intro q hq
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hq
    rcases hq with (h | ⟨i, h⟩) | ⟨i, h⟩ <;> exact Nat.prime_of_mem_primeFactors h
  · unfold CoreArithmeticNs3828.IsPolyPrimeSpectrumIdealMemPred CoreArithmeticNs3828.IsPrimeSpectrumIdealValExistsPred CoreArithmeticNs3828.IsPrimeSpectrumIdealValLePred
    refine ⟨fun q hq matrix_linear_lt_lem_254 => ?_, fun q hq h_mem_hyp_2486 => ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Nat.mem_primeFactors.2 ⟨hq, Int.natCast_dvd.1 matrix_linear_lt_lem_254, Int.natAbs_ne_zero.2 hn.ne'⟩))
    have hE : ∀ i, q ∉ abelianHeightsDef_718 (e i) := fun i h => h_mem_hyp_2486 (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩)))
    have h_step_hyp_29610 : ∀ i, q ∉ abelianHeightsDef_718 (e₂ i) := fun i h => h_mem_hyp_2486 (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩))
    have core_arithmetic_eq_lem_15176 : ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal → ∀ i,
        w.valuation L' (e i) ≤ 1 := fun w hw i => val_le_of_prime_spectrum_ideal_lem_14 w hq hw (hE i)
    have hv₂ : ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal → ∀ i,
        w.valuation L' (algebraMap L L' (e₂ i)) ≤ 1 := fun w hw i =>
      val_le_of_prime_spectrum_ideal_lem w hq hw (h_step_hyp_29610 i)
    refine ⟨fun w hw => ⟨?_, ?_⟩, fun w hw => ⟨fun a => core_arithmetic_eq_lem_15176 w hw (Sum.inr (Sum.inl (Sum.inl a))),
      a₀, ?_⟩, fun j w hw => core_arithmetic_eq_lem_15176 w hw (Sum.inr (Sum.inl (Sum.inr j))),
      fun w hw => ⟨fun f => core_arithmetic_eq_lem_15176 w hw (Sum.inr (Sum.inr f)), f₀, ?_⟩⟩
    · refine val_eq_of_prime_spectrum_lem_64 w ((map_ne_zero _).2 h_poly_hyp_90) (hv₂ w hw 0) ?_
      rw [← map_inv₀]
      exact hv₂ w hw 1
    · exact val_eq_of_prime_spectrum_lem_64 w h_ne_zero_hyp_1506 (core_arithmetic_eq_lem_15176 w hw (Sum.inl 0)) (core_arithmetic_eq_lem_15176 w hw (Sum.inl 1))
    · exact val_eq_of_prime_spectrum_lem_64 w hx0 (core_arithmetic_eq_lem_15176 w hw (Sum.inr (Sum.inl (Sum.inl a₀))))
        (core_arithmetic_eq_lem_15176 w hw (Sum.inl 2))
    · exact val_eq_of_prime_spectrum_lem_64 w h_prod_ne_zero_hyp_6 (core_arithmetic_eq_lem_15176 w hw (Sum.inr (Sum.inr f₀))) (core_arithmetic_eq_lem_15176 w hw (Sum.inl 3))
  · have h_log_hyp_70 : ∀ q : ℕ, 0 ≤ Real.log q := fun q => Real.log_natCast_nonneg q
    have s1 := sum_le_lem_484
      (s := n.natAbs.primeFactors ∪ Finset.univ.biUnion fun i => abelianHeightsDef_718 (e i))
      (t := Finset.univ.biUnion fun i => abelianHeightsDef_718 (e₂ i)) h_log_hyp_70
    have s2 := sum_le_lem_484 (s := n.natAbs.primeFactors)
      (t := Finset.univ.biUnion fun i => abelianHeightsDef_718 (e i)) h_log_hyp_70
    have witt_subspace_eq_lem_2272 := sum_le_lem_692 Finset.univ (fun i => abelianHeightsDef_718 (e i)) h_log_hyp_70
    have witt_subspace_eq_lem_3180 := sum_le_lem_692 Finset.univ (fun i => abelianHeightsDef_718 (e₂ i)) h_log_hyp_70
    have witt_subspace_le_lem_560 : ∑ q ∈ n.natAbs.primeFactors, Real.log q ≤ Real.log n := by
      have := log_sum_ne_lem (Int.natAbs_ne_zero.2 hn.ne')
      rwa [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hn)] at this
    have core_arithmetic_eq_lem_5898 : ∑ i, ∑ q ∈ abelianHeightsDef_718 (e i), Real.log q ≤
        Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) * (finrank ℚ L' * (A * T)) := by
      refine (Finset.sum_le_sum fun i _ => (log_height_log_sum_le_lem_6 (e i)).trans (heH i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have val_mem_lem_44 : ∑ i, ∑ q ∈ abelianHeightsDef_718 (e₂ i), Real.log q ≤ 2 * (finrank ℚ L * (A * T)) := by
      refine (Finset.sum_le_sum fun i _ => (log_height_log_sum_le_lem_6 (e₂ i)).trans (h_log_height_hyp_34 i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have h_eq_hyp_2210 := abelian_heights_le_lem_566 (h_card_le_hyp_258.trans h_le_hyp_1434) h_le_hyp_1160 h_finrank_le_hyp_14 hwr
      (Nat.cast_nonneg (Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ))))
    have h_eq_hyp_860 := mul_le_mul_of_nonneg_right hconst val_fld_2864
    linarith only [s1, s2, witt_subspace_eq_lem_2272, witt_subspace_eq_lem_3180, witt_subspace_le_lem_560, core_arithmetic_eq_lem_5898, val_mem_lem_44, h_eq_hyp_2210, h_eq_hyp_860]

end Arithmetic2.AbelianHeights
