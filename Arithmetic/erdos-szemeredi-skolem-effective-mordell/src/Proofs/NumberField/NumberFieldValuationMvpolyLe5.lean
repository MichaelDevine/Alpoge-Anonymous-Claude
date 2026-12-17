module
public import Proofs.WittVector.WittIntermediateFieldNumberField
public import Mathlib.Computability.Primrec.Basic

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField Height Module IsDedekindDomain

section AuxNs1028

variable {K : Type} [Field K] [NumberField K]

private lemma finrank_log_le_lem_18 (n : ℕ) :
    logHeight₁ (n : K) ≤ finrank ℚ K * Real.log n := by
  have hn : ((n : ℕ) : K) = ∑ _i ∈ Finset.range n, (1 : K) := by simp
  rw [hn]
  refine (logHeight₁_sum_le _ _).trans ?_
  simp [logHeight₁_one, totalWeight_eq_finrank]

private lemma aux_le_lem_1833 (c : ℤ) :
    logHeight₁ (c : K) ≤ finrank ℚ K * Real.log c.natAbs := by
  rcases Int.natAbs_eq c with h | h <;> rw [h] <;>
    simpa using finrank_log_le_lem_18 (K := K) c.natAbs

private lemma log_le_lem_600 {a b : ℕ} (h : a ≤ b) : Real.log a ≤ Real.log b := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simpa using Real.log_natCast_nonneg b
  · exact Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast h)

private lemma aux_le_lem_2148 (c : ℚ) :
    logHeight₁ (c : K) ≤ 2 * finrank ℚ K * logHeight₁ c := by
  have hc : (c : K) = (c.num : K) * ((c.den : ℤ) : K)⁻¹ := by
    rw [Rat.cast_def]; push_cast; ring
  rw [hc]
  refine (logHeight₁_mul_le _ _).trans ?_
  rw [logHeight₁_inv]
  have h1 := aux_le_lem_1833 (K := K) c.num
  have h2 := aux_le_lem_1833 (K := K) (c.den : ℤ)
  have hm := Rat.logHeight₁_eq_log_max c
  have hnum : Real.log (c.num.natAbs : ℝ) ≤ logHeight₁ c := by
    rw [hm]; exact log_le_lem_600 (le_max_left _ _)
  have hden : Real.log ((c.den : ℤ).natAbs : ℝ) ≤ logHeight₁ c := by
    rw [hm, Int.natAbs_natCast]; exact log_le_lem_600 (le_max_right _ _)
  have hw : (0 : ℝ) ≤ finrank ℚ K := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hnum hw, mul_le_mul_of_nonneg_left hden hw]

private lemma aeval_sum_le_lem (p : Polynomial ℚ) (θ : K) :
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
  exact aux_le_lem_2148 _

private lemma mvpoly_finrank_le_lem_3 {ι : Type} [Fintype ι] (P : MvPolynomial ι ℤ) (x : ι → K)
    (B : ℝ) (hx : ∀ i, logHeight₁ (x i) ≤ B) :
    logHeight₁ (MvPolynomial.aeval x P) ≤ finrank ℚ K * (Real.log P.support.card +
      ∑ m ∈ P.support, Real.log (P.coeff m).natAbs) +
      (∑ m ∈ P.support, ∑ i, (m i : ℝ)) * B := by
  rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
  have key : ∀ m ∈ P.support, logHeight₁ (algebraMap ℤ K (P.coeff m) * ∏ i, x i ^ m i) ≤
      finrank ℚ K * Real.log (P.coeff m).natAbs + (∑ i, (m i : ℝ)) * B := by
    intro m _
    refine (logHeight₁_mul_le _ _).trans (add_le_add ?_ ?_)
    · rw [eq_intCast]; exact aux_le_lem_1833 _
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

private lemma finrank_le_lem_27 {β : K} {B : ℝ}
    (h : logHeight ![(1 : K), β] / finrank ℚ K ≤ B) : logHeight₁ β ≤ finrank ℚ K * B := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]
  have hpos : (0 : ℝ) < finrank ℚ K := by exact_mod_cast finrank_pos
  rwa [div_le_iff₀ hpos, mul_comm] at h

end AuxNs1028

section Primes

private lemma log_sum_le_lem_57 {N : ℕ} (hN : N ≠ 0) :
    ∑ q ∈ N.primeFactors, Real.log q ≤ Real.log N := by
  calc ∑ q ∈ N.primeFactors, Real.log q = Real.log ((∏ q ∈ N.primeFactors, q : ℕ) : ℝ) := by
        push_cast
        rw [Real.log_prod]
        intro q hq
        exact_mod_cast (Nat.prime_of_mem_primeFactors hq).ne_zero
    _ ≤ Real.log N :=
        log_le_lem_600 (Nat.le_of_dvd (Nat.pos_of_ne_zero hN) (Nat.prod_primeFactors_dvd _))

private lemma sum_le_of_finset_lem_40 {s t : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) :
    ∑ q ∈ s ∪ t, f q ≤ ∑ q ∈ s, f q + ∑ q ∈ t, f q := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun q _ => hf q)

private lemma i_union_sum_le_of_finset_lem_6 {α : Type} (s : Finset α)
    (F : α → Finset ℕ) {f : ℕ → ℝ} (hf : ∀ q, 0 ≤ f q) :
    ∑ q ∈ s.biUnion F, f q ≤ ∑ a ∈ s, ∑ q ∈ F a, f q := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    linarith [sum_le_of_finset_lem_40 (s := F a) (t := s.biUnion F) hf]

variable {K : Type} [Field K] [NumberField K]

private def finsetDef_381 (β : K) : Finset ℕ := (Algebra.natDenominator β).primeFactors

private lemma aux_ne_zero_lem_461 (β : K) : Algebra.natDenominator β ≠ 0 := by
  obtain ⟨n, hn, -, hint⟩ := NumberField.exists_nat_le_mulHeight₁ β
  rw [← nsmul_eq_mul, ← Algebra.natDenominator_dvd_iff] at hint
  intro h
  rw [h] at hint
  exact hn (Nat.eq_zero_of_zero_dvd hint)

private lemma log_sum_le_lem_69 (β : K) :
    ∑ q ∈ finsetDef_381 β, Real.log q ≤ logHeight₁ β := by
  have h0 := aux_ne_zero_lem_461 β
  refine (log_sum_le_lem_57 h0).trans ?_
  rw [logHeight₁_eq_log_mulHeight₁]
  exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero h0)
    (natDenominator_le_mulHeight₁ β)

omit [NumberField K] in
private lemma of_prime_lem_140 (w : HeightOneSpectrum (𝓞 K)) {q m : ℕ} (hq : q.Prime)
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

private lemma le_of_prime_lem_64 (w : HeightOneSpectrum (𝓞 K)) {q m : ℕ}
    {β : K} (hq : q.Prime) (hqm : ¬ q ∣ m) (hw : (q : 𝓞 K) ∈ w.asIdeal)
    (hint : IsIntegral ℤ ((m : K) * β)) : w.valuation K β ≤ 1 := by
  have h1 : w.valuation K ((m : K) * β) ≤ 1 := by
    have : (m : K) * β = algebraMap (𝓞 K) K (⟨(m : K) * β, hint⟩ : 𝓞 K) := rfl
    rw [this]
    exact w.valuation_le_one _
  have h2 : w.valuation K (m : K) = 1 := by
    have : (m : K) = algebraMap (𝓞 K) K (m : 𝓞 K) := by simp
    rw [this]
    exact w.valuation_eq_one_iff_notMem.2 (of_prime_lem_140 w hq hqm hw)
  rwa [map_mul, h2, one_mul] at h1

private lemma le_of_prime_lem_78 (w : HeightOneSpectrum (𝓞 K)) {q : ℕ} {β : K}
    (hq : q.Prime) (hw : (q : 𝓞 K) ∈ w.asIdeal) (h_step_32101 : q ∉ finsetDef_381 β) :
    w.valuation K β ≤ 1 := by
  refine le_of_prime_lem_64 w hq (m := Algebra.natDenominator β) ?_ hw ?_
  · exact fun h => h_step_32101 (Nat.mem_primeFactors.2 ⟨hq, h, aux_ne_zero_lem_461 β⟩)
  · rw [← nsmul_eq_mul]; exact Algebra.isIntegral_natDenominator_smul β

private lemma alg_hom_le_of_number_field_prime_lem {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (w : HeightOneSpectrum (𝓞 L')) {q : ℕ} {β : L}
    (hq : q.Prime) (hw : (q : 𝓞 L') ∈ w.asIdeal) (h_step_32101 : q ∉ finsetDef_381 β) :
    w.valuation L' (algebraMap L L' β) ≤ 1 := by
  refine le_of_prime_lem_64 w hq (m := Algebra.natDenominator β) ?_ hw ?_
  · exact fun h => h_step_32101 (Nat.mem_primeFactors.2 ⟨hq, h, aux_ne_zero_lem_461 β⟩)
  · have hint := Algebra.isIntegral_natDenominator_smul β
    rw [nsmul_eq_mul] at hint
    have := hint.map (algebraMap L L').toIntAlgHom
    simpa using this

private lemma aux_eq_lem_13679 (w : HeightOneSpectrum (𝓞 K)) {β : K} (hβ : β ≠ 0)
    (h1 : w.valuation K β ≤ 1) (h2 : w.valuation K β⁻¹ ≤ 1) : w.valuation K β = 1 := by
  rw [map_inv₀] at h2
  have hpos : 0 < w.valuation K β := by
    rw [zero_lt_iff]; exact (Valuation.ne_zero_iff _).2 hβ
  exact le_antisymm h1 ((inv_le_one₀ hpos).1 h2)

end Primes

section Bounds

private lemma poly_finrank_le_of_number_field_lem {L : Type} [Field L] [NumberField L] {θ : L} {d : ℕ}
    {B aux_sym_7990 : ℝ} (hd : finrank ℚ L ≤ d) (hθ : logHeight₁ θ ≤ B)
    (hc : ∀ k, logHeight₁ ((minpoly ℚ θ).coeff k) ≤ aux_sym_7990) (hB : 0 ≤ B) (hBc : 0 ≤ aux_sym_7990) :
    logHeight₁ (Polynomial.aeval θ (Polynomial.derivative (minpoly ℚ θ))) ≤
      finrank ℚ L * Real.log (d + 1) +
        (d + 1) * (2 * finrank ℚ L * (aux_sym_7990 + Real.log (d + 1)) + d * B) := by
  set p := Polynomial.derivative (minpoly ℚ θ) with hp
  have hN : p.natDegree ≤ d :=
    (Polynomial.natDegree_derivative_le _).trans ((Nat.sub_le _ _).trans
      ((minpoly.natDegree_le θ).trans hd))
  have hw : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have aux_sym_5417 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
  refine (aeval_sum_le_lem p θ).trans ?_
  have hN' : (p.natDegree : ℝ) ≤ d := by exact_mod_cast hN
  have h_step_12338 : ∀ i ∈ Finset.range (p.natDegree + 1),
      2 * (finrank ℚ L : ℝ) * logHeight₁ (p.coeff i) + i * logHeight₁ θ ≤
        2 * finrank ℚ L * (aux_sym_7990 + Real.log (d + 1)) + d * B := by
    intro i hi
    have hi' : (i : ℝ) ≤ d := by
      have := Finset.mem_range.1 hi
      exact_mod_cast (Nat.lt_succ_iff.1 this).trans hN
    have hcoeff : logHeight₁ (p.coeff i) ≤ aux_sym_7990 + Real.log (d + 1) := by
      rw [hp, Polynomial.coeff_derivative]
      refine (logHeight₁_mul_le _ _).trans (add_le_add (hc _) ?_)
      have h1 := finrank_log_le_lem_18 (K := ℚ) (i + 1)
      rw [Module.finrank_self, Nat.cast_one, one_mul] at h1
      push_cast at h1
      exact h1.trans (Real.log_le_log (by positivity) (by linarith))
    have h_step_23956 : (i : ℝ) * logHeight₁ θ ≤ d * B :=
      mul_le_mul hi' hθ (zero_le_logHeight₁ θ) aux_sym_6653
    nlinarith [mul_le_mul_of_nonneg_left hcoeff (by positivity : (0 : ℝ) ≤ 2 * finrank ℚ L)]
  have hsum := Finset.sum_le_sum h_step_12338
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
  have hτ : 0 ≤ 2 * (finrank ℚ L : ℝ) * (aux_sym_7990 + Real.log (d + 1)) + d * B := by positivity
  have h1 : (finrank ℚ L : ℝ) * Real.log (p.natDegree + 1) ≤ finrank ℚ L * Real.log (d + 1) :=
    mul_le_mul_of_nonneg_left (Real.log_le_log (by positivity) (by linarith)) hw
  have h2 : ((p.natDegree + 1 : ℕ) : ℝ) * (2 * (finrank ℚ L : ℝ) * (aux_sym_7990 + Real.log (d + 1)) + d * B)
      ≤ (d + 1) * (2 * finrank ℚ L * (aux_sym_7990 + Real.log (d + 1)) + d * B) :=
    mul_le_mul_of_nonneg_right (by push_cast; linarith) hτ
  linarith

private lemma aux_le_lem_4872 {w d T P C' aux_sym_6360 : ℝ} (hw : 0 ≤ w) (h_step_40688 : w ≤ d) (hT : 1 ≤ T)
    (hP : 0 ≤ P) (hC' : 0 ≤ C') (hlg : 0 ≤ aux_sym_6360) :
    w * aux_sym_6360 + (d + 1) * (2 * w * (C' * (w * (P * T) + 1) + aux_sym_6360) + d * (w * (P * T))) ≤
      w * ((aux_sym_6360 + (d + 1) * (2 * (C' * (d * P + 1) + aux_sym_6360) + d * P)) * T) := by
  have hd : 0 ≤ d := hw.trans h_step_40688
  have h_step_44540 : 0 ≤ P * T := mul_nonneg hP (by linarith)
  have e1 : w * aux_sym_6360 ≤ w * (aux_sym_6360 * T) := mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hlg hT) hw
  have e2 : C' * (w * (P * T) + 1) ≤ C' * ((d * P + 1) * T) := by
    refine mul_le_mul_of_nonneg_left ?_ hC'
    have := mul_le_mul_of_nonneg_right h_step_40688 h_step_44540
    linarith
  have aux_sym_7858 : 2 * w * (C' * (w * (P * T) + 1) + aux_sym_6360) ≤ 2 * w * (C' * ((d * P + 1) * T) + aux_sym_6360 * T) :=
    mul_le_mul_of_nonneg_left (add_le_add e2 (le_mul_of_one_le_right hlg hT)) (by linarith)
  have aux_sym_755 := mul_le_mul_of_nonneg_left (add_le_add_left aux_sym_7858 (d * (w * (P * T))))
    (by linarith : (0 : ℝ) ≤ d + 1)
  have aux_sym_6595 : w * (aux_sym_6360 * T) + (d + 1) * (d * (w * (P * T)) + 2 * w * (C' * ((d * P + 1) * T) +
      aux_sym_6360 * T)) = w * ((aux_sym_6360 + (d + 1) * (2 * (C' * (d * P + 1) + aux_sym_6360) + d * P)) * T) := by ring
  have aux_sym_8197 : (d + 1) * (2 * w * (C' * (w * (P * T) + 1) + aux_sym_6360) + d * (w * (P * T))) =
      (d + 1) * (d * (w * (P * T)) + 2 * w * (C' * (w * (P * T) + 1) + aux_sym_6360)) := by ring
  linarith

private lemma aux_le_lem_1522 {w K1 K2 P T B : ℝ} (hw : 0 ≤ w) (hK1 : 0 ≤ K1) (hT : 1 ≤ T)
    (hB : K1 + K2 * P ≤ B) : w * K1 + K2 * (w * (P * T)) ≤ w * (B * T) := by
  have h1 : w * K1 ≤ w * K1 * T := le_mul_of_one_le_right (mul_nonneg hw hK1) hT
  have h2 : w * T * (K1 + K2 * P) ≤ w * T * B :=
    mul_le_mul_of_nonneg_left hB (mul_nonneg hw (by linarith))
  linarith

private lemma aux_le_lem_5175 {ln P T A w w' d N : ℝ} (hln : ln ≤ P * T) (h_step_4202 : 0 ≤ A * T)
    (hw' : w' ≤ d) (hw : w ≤ d) (hN : 0 ≤ N) :
    ln + N * (w' * (A * T)) + 2 * (w * (A * T)) ≤ (P + d * A * (N + 2)) * T := by
  have t1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hw' h_step_4202) hN
  have t2 := mul_le_mul_of_nonneg_right hw h_step_4202
  linarith

end Bounds

private def auxDef_4302 (N : ℕ) : ℕ := (N + 1) ^ (2 * N)

private def aux_decl_690 (N : ℕ) : ℕ := auxDef_4302 N * (1 + N + N * N)

private def auxDef_4323 (c N : ℕ) : ℕ :=
  (N + 1) + (N + 1) * (2 * (c * (N * N + 1) + (N + 1)) + N * N)

private def auxDef_7126 (c N : ℕ) : ℕ := N + aux_decl_690 N + auxDef_4323 c N

private def auxDef_2356 (c N : ℕ) : ℕ := N + N * auxDef_7126 c N * (3 * N + 6)

private lemma computable_lem_109 : Primrec fun x : ℕ × ℕ => auxDef_2356 x.1 x.2 := by
  have add {f g : ℕ × ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x + g x :=
    Primrec.nat_add.comp hf hg
  have mul {f g : ℕ × ℕ → ℕ} (hf : Primrec f) (hg : Primrec g) : Primrec fun x => f x * g x :=
    Primrec.nat_mul.comp hf hg
  have hN : Primrec fun x : ℕ × ℕ => x.2 := Primrec.snd
  have hk (k : ℕ) : Primrec fun _ : ℕ × ℕ => k := Primrec.const k
  have hS : Primrec fun x : ℕ × ℕ => auxDef_4302 x.2 :=
    (Primrec₂.unpaired'.1 Nat.Primrec.pow).comp (add hN (hk 1)) (mul (hk 2) hN)
  have hNN : Primrec fun x : ℕ × ℕ => x.2 * x.2 := mul hN hN
  have hN1 : Primrec fun x : ℕ × ℕ => x.2 + 1 := add hN (hk 1)
  have hD : Primrec fun x : ℕ × ℕ => auxDef_4323 x.1 x.2 :=
    add hN1 (mul hN1 (add (mul (hk 2) (add (mul Primrec.fst (add hNN (hk 1))) hN1)) hNN))
  have hA : Primrec fun x : ℕ × ℕ => auxDef_7126 x.1 x.2 :=
    add (add hN (mul hS (add (add (hk 1) hN) hNN))) hD
  exact add hN (mul (mul hN hA) (add (mul (hk 3) hN) (hk 6)))

private lemma computable_lem_657 {G : ℕ → ℕ} (hG : Computable G) :
    Computable fun N => auxDef_2356 (G N) N :=
  computable_lem_109.to_comp.comp (Computable.pair hG Computable.id)

private lemma card_le_of_mvpoly_lem_13 {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) {N : ℕ}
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

private lemma log_card_le_of_mvpoly_lem {σ : Type} [Fintype σ] (P : MvPolynomial σ ℤ) {N : ℕ}
    (hσ : Fintype.card σ ≤ 2 * N) (aux_sym_8921 : P.totalDegree ≤ N) (aux_sym_8282 : ∀ a, |P.coeff a| ≤ N) :
    Real.log P.support.card + ∑ m ∈ P.support, Real.log (P.coeff m).natAbs +
      (∑ m ∈ P.support, ∑ i, (m i : ℝ)) * N ≤ (aux_decl_690 N : ℝ) := by
  have hS : (P.support.card : ℝ) ≤ auxDef_4302 N := by
    exact_mod_cast (card_le_of_mvpoly_lem_13 P aux_sym_8921).trans
      (Nat.pow_le_pow_right (Nat.succ_pos N) hσ)
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have h1 : Real.log P.support.card ≤ P.support.card := Real.log_le_self (Nat.cast_nonneg _)
  have h2 : ∑ m ∈ P.support, Real.log (P.coeff m).natAbs ≤ P.support.card * (N : ℝ) := by
    refine (Finset.sum_le_card_nsmul _ _ (N : ℝ) fun m _ => ?_).trans (nsmul_eq_mul _ _).le
    have hc : ((P.coeff m).natAbs : ℤ) ≤ N := by rw [Int.natCast_natAbs]; exact aux_sym_8282 m
    exact (Real.log_le_self (Nat.cast_nonneg _)).trans (by exact_mod_cast hc)
  have h3 : ∑ m ∈ P.support, ∑ i, (m i : ℝ) ≤ P.support.card * (N : ℝ) := by
    refine (Finset.sum_le_card_nsmul _ _ (N : ℝ) fun m hm => ?_).trans (nsmul_eq_mul _ _).le
    have hd := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype m (fun _ e => e) (fun _ => rfl)] at hd
    exact_mod_cast hd.trans aux_sym_8921
  have h_step_54981 := mul_le_mul_of_nonneg_right h3 hN
  have h4 : (P.support.card : ℝ) * N ≤ auxDef_4302 N * N := mul_le_mul_of_nonneg_right hS hN
  have h5 : (P.support.card : ℝ) * N * N ≤ auxDef_4302 N * N * N :=
    mul_le_mul_of_nonneg_right h4 hN
  have hF : (aux_decl_690 N : ℝ) = auxDef_4302 N * (1 + N + N * N) := by
    simp only [aux_decl_690]; push_cast; ring
  rw [hF]
  nlinarith

theorem aux_lem_15497 : auxDef_651 := by
  rintro ⟨G, h_step_32086, h_step_34840⟩
  refine ⟨fun N => auxDef_2356 (G N) N, computable_lem_657 h_step_32086, ?_⟩
  intro 𝒞 N g d aux_sym_2821 C₀ a₀ α hsize h_step_26496 h_step_27621 hKN h_step_9554
  obtain ⟨-, -, -, -, -, -, h_step_26345, h_step_5579, h_step_16137, -, -, -, h_step_31419, -, -⟩ := hsize
  have h_step_41877 := h_step_34840 N d h_step_27621
  set P : ℝ := (N : ℝ) with h_step_45036
  set C' : ℝ := (G N : ℝ) with h_step_49959
  have hP : 0 ≤ P := Nat.cast_nonneg N
  have h_step_18798 : (C₀ : ℝ) ≤ P := by rw [h_step_45036]; exact_mod_cast h_step_9554
  have hC' : 0 ≤ C' := Nat.cast_nonneg _
  have aux_sym_6653 : (0 : ℝ) ≤ d := Nat.cast_nonneg d
  have h_step_9018 : (d : ℝ) ≤ N := by exact_mod_cast h_step_27621
  have hlg : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith only [aux_sym_6653])
  have hK1 : ∀ f, 0 ≤ Real.log (𝒞.W f).support.card +
      ∑ m ∈ (𝒞.W f).support, Real.log ((𝒞.W f).coeff m).natAbs := fun f =>
    add_nonneg (Real.log_natCast_nonneg _) (Finset.sum_nonneg fun _ _ => Real.log_natCast_nonneg _)
  set h_step_37637 : ℝ := (aux_decl_690 N : ℝ) with h_step_34061
  have h_step_15681 : ∀ f, (Real.log (𝒞.W f).support.card +
      ∑ m ∈ (𝒞.W f).support, Real.log ((𝒞.W f).coeff m).natAbs) +
      (∑ m ∈ (𝒞.W f).support, ∑ i, (m i : ℝ)) * P ≤ h_step_37637 := fun f =>
    log_card_le_of_mvpoly_lem (𝒞.W f) (by rw [Fintype.card_sum]; omega) (h_step_31419 f).1 (h_step_31419 f).2
  set aux_sym_8442 : ℝ := Real.log ((d : ℝ) + 1) +
      (d + 1) * (2 * (C' * (d * P + 1) + Real.log ((d : ℝ) + 1)) + d * P) with h_step_18827
  have h_step_14525 : aux_sym_8442 ≤ auxDef_4323 (G N) N := by
    have hl : Real.log ((d : ℝ) + 1) ≤ N + 1 :=
      (Real.log_le_self (by linarith only [aux_sym_6653])).trans (by linarith only [h_step_9018])
    simp only [h_step_18827, h_step_45036, h_step_49959, auxDef_4323]
    push_cast
    gcongr
  set A : ℝ := (auxDef_7126 (G N) N : ℝ) with h_step_53407
  have h_step_8587 : A = P + h_step_37637 + (auxDef_4323 (G N) N : ℝ) := by
    simp only [h_step_53407, auxDef_7126, h_step_45036, h_step_34061]; push_cast; ring
  have h_step_25723 : 0 ≤ h_step_37637 := Nat.cast_nonneg _
  have h_step_55403 : (0 : ℝ) ≤ auxDef_4323 (G N) N := Nat.cast_nonneg _
  have h_step_13420 : P ≤ A := by rw [h_step_8587]; linarith only [h_step_25723, h_step_55403]
  have h_step_17853 : h_step_37637 ≤ A := by rw [h_step_8587]; linarith only [hP, h_step_55403]
  have h_step_54677 : aux_sym_8442 ≤ A := by rw [h_step_8587]; linarith only [hP, h_step_25723, h_step_14525]
  have hA : 0 ≤ A := hP.trans h_step_13420
  have hcard : (Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) : ℝ) + 2 ≤ 3 * N + 6 := by
    have : Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) + 2 ≤ 3 * N + 6 := by
      simp only [Fintype.card_sum, Fintype.card_fin]; omega
    exact_mod_cast this
  have hconst : P + d * A * (Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) + 2) ≤
      (auxDef_2356 (G N) N : ℝ) := by
    have e : (auxDef_2356 (G N) N : ℝ) = P + N * A * (3 * N + 6) := by
      simp only [auxDef_2356, h_step_45036, h_step_53407]; push_cast; ring
    rw [e]
    linarith only [mul_le_mul (mul_le_mul_of_nonneg_right h_step_9018 hA) hcard (by positivity)
      (by positivity)]
  intro L L' _ _ _ _ _ t y D n h_step_52168 hvalid hbdd h_step_14893 h_step_7003 hx hG hn h_step_31351
  beta_reduce
  classical
  have aux_sym_5952 : 0 ≤ numberFieldFinrankDef_40 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  generalize h_step_53689 : numberFieldFinrankDef_40 t + 1 = T at *
  have hT : 1 ≤ T := by linarith only [aux_sym_5952, h_step_53689]
  have aux_sym_4786 : 0 ≤ T := by linarith only [hT]
  have h_step_4202 : 0 ≤ A * T := mul_nonneg hA aux_sym_4786
  have h_step_44540 : 0 ≤ P * T := mul_nonneg hP aux_sym_4786
  have h_step_10411 : finrank ℚ L' ≤ d := h_step_52168.1
  have h_step_10583 : finrank ℚ L ≤ finrank ℚ L' := by
    rw [← Module.finrank_mul_finrank ℚ L L']
    exact Nat.le_mul_of_pos_right _ finrank_pos
  have h_step_40688 : finrank ℚ L ≤ d := h_step_10583.trans h_step_10411
  have h_step_5986 : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast h_step_10411
  have hwr : (finrank ℚ L : ℝ) ≤ d := by exact_mod_cast h_step_40688
  have hw' : (0 : ℝ) ≤ finrank ℚ L' := Nat.cast_nonneg _
  have hw : (0 : ℝ) ≤ finrank ℚ L := Nat.cast_nonneg _
  have h_step_5293 : C₀ * T ≤ P * T := mul_le_mul_of_nonneg_right h_step_18798 aux_sym_4786
  have h_step_21637 : (finrank ℚ L' : ℝ) * (P * T) ≤ finrank ℚ L' * (A * T) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_13420 aux_sym_4786) hw'
  have hxH : ∀ v, logHeight₁ (D.aux_sym_296 t y v) ≤ finrank ℚ L' * (P * T) := fun v =>
    finrank_le_lem_27 ((hx v).trans h_step_5293)
  have hGH : logHeight₁ D.G ≤ finrank ℚ L' * (P * T) := finrank_le_lem_27 (hG.trans h_step_5293)
  have h_step_54019 : logHeight₁ D.aux_sym_5344 ≤ finrank ℚ L * (P * T) :=
    finrank_le_lem_27 (h_step_7003.trans h_step_5293)
  have h_step_38099 : ∀ f, logHeight₁ (MvPolynomial.aeval (D.aux_sym_296 t y) (𝒞.W f)) ≤
      finrank ℚ L' * (A * T) := fun f =>
    (mvpoly_finrank_le_lem_3 (𝒞.W f) (D.aux_sym_296 t y) _ hxH).trans
      (aux_le_lem_1522 hw' (hK1 f) hT ((h_step_15681 f).trans h_step_17853))
  have h_step_36023 : ∀ k, logHeight₁ ((minpoly ℚ D.aux_sym_5344).coeff k) ≤
      C' * (finrank ℚ L * (P * T) + 1) := by
    intro k
    have h := (h_step_41877 L h_step_40688 D.aux_sym_5344 hvalid.2.1).1 k
    rw [logHeight_swap, ← logHeight₁_eq_logHeight, logHeight_swap,
      ← logHeight₁_eq_logHeight] at h
    exact h.trans (mul_le_mul_of_nonneg_left (by linarith only [h_step_54019]) hC')
  have h_step_25393 : logHeight₁ (Polynomial.aeval D.aux_sym_5344 (Polynomial.derivative (minpoly ℚ D.aux_sym_5344))) ≤
      finrank ℚ L * (A * T) := by
    have h := (poly_finrank_le_of_number_field_lem h_step_40688 h_step_54019 h_step_36023 (mul_nonneg hw h_step_44540)
      (mul_nonneg hC' (add_nonneg (mul_nonneg hw h_step_44540) zero_le_one))).trans
      (aux_le_lem_4872 hw hwr hT hP hC' hlg)
    rw [← h_step_18827] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h_step_54677 aux_sym_4786) hw)
  have h_step_51377 : Polynomial.aeval D.aux_sym_5344 (Polynomial.derivative (minpoly ℚ D.aux_sym_5344)) ≠ 0 :=
    (Algebra.IsSeparable.isSeparable ℚ D.aux_sym_5344).aeval_derivative_ne_zero (minpoly.aeval ℚ D.aux_sym_5344)
  have h_step_41509 : D.G ≠ 0 := hvalid.2.2.2.1
  have hx0 : D.aux_sym_296 t y (Sum.inl a₀) ≠ 0 := by
    have h : D.aux_sym_296 t y (Sum.inl a₀) = algebraMap L L' (D.s * t a₀) := rfl
    rw [h]
    exact (map_ne_zero _).2 (mul_ne_zero hvalid.2.2.1 h_step_52168.2.2.2.2.1)
  obtain ⟨f₀, h_step_30850⟩ : ∃ f₀, MvPolynomial.aeval (D.aux_sym_296 t y) (𝒞.W f₀) ≠ 0 := by
    let φ : L' →+* ℂ := (IsAlgClosed.lift : L' →ₐ[ℚ] ℂ).toRingHom
    obtain ⟨⟨f₀, hf₀⟩, -⟩ := hbdd.2.2.2.2.2.1 φ
    refine ⟨f₀, fun h => ?_⟩
    have h1 : D.omega t y f₀ = MvPolynomial.aeval (D.aux_sym_296 t y) (𝒞.W f₀) / D.G := rfl
    rw [h, zero_div] at h1
    rw [h1, map_zero, norm_zero] at hf₀
    exact absurd hf₀ (not_le.2 (Real.exp_pos _))
  let e : Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ) → L' :=
    Sum.elim ![D.G, D.G⁻¹, (D.aux_sym_296 t y (Sum.inl a₀))⁻¹,
      (MvPolynomial.aeval (D.aux_sym_296 t y) (𝒞.W f₀))⁻¹]
      (Sum.elim (D.aux_sym_296 t y) fun f => MvPolynomial.aeval (D.aux_sym_296 t y) (𝒞.W f))
  let e₂ : Fin 2 → L := ![Polynomial.aeval D.aux_sym_5344 (Polynomial.derivative (minpoly ℚ D.aux_sym_5344)),
    (Polynomial.aeval D.aux_sym_5344 (Polynomial.derivative (minpoly ℚ D.aux_sym_5344)))⁻¹]
  have heH : ∀ i, logHeight₁ (e i) ≤ finrank ℚ L' * (A * T) := by
    rintro (i | (v | f))
    · fin_cases i
      · exact hGH.trans h_step_21637
      · exact (logHeight₁_inv D.G).le.trans (hGH.trans h_step_21637)
      · exact (logHeight₁_inv _).le.trans ((hxH _).trans h_step_21637)
      · exact (logHeight₁_inv _).le.trans (h_step_38099 f₀)
    · exact (hxH v).trans h_step_21637
    · exact h_step_38099 f
  have h_step_18926 : ∀ i, logHeight₁ (e₂ i) ≤ finrank ℚ L * (A * T) := by
    intro i
    fin_cases i
    · exact h_step_25393
    · exact (logHeight₁_inv _).le.trans h_step_25393
  refine ⟨(n.natAbs.primeFactors ∪ Finset.univ.biUnion fun i => finsetDef_381 (e i)) ∪
    Finset.univ.biUnion fun i => finsetDef_381 (e₂ i), ?_, ?_, ?_⟩
  · intro q hq
    simp only [Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and] at hq
    rcases hq with (h | ⟨i, h⟩) | ⟨i, h⟩ <;> exact Nat.prime_of_mem_primeFactors h
  · unfold aux_sym_10522.finsetDef_191 aux_sym_10522.auxDef_5842 aux_sym_10522.auxDef_5568
    refine ⟨fun q hq aux_sym_5980 => ?_, fun q hq h_step_32101 => ?_⟩
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (Nat.mem_primeFactors.2 ⟨hq, Int.natCast_dvd.1 aux_sym_5980, Int.natAbs_ne_zero.2 hn.ne'⟩))
    have hE : ∀ i, q ∉ finsetDef_381 (e i) := fun i h => h_step_32101 (Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩)))
    have h_step_26162 : ∀ i, q ∉ finsetDef_381 (e₂ i) := fun i h => h_step_32101 (Finset.mem_union_right _
      (Finset.mem_biUnion.2 ⟨i, Finset.mem_univ _, h⟩))
    have aux_sym_6589 : ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal → ∀ i,
        w.valuation L' (e i) ≤ 1 := fun w hw i => le_of_prime_lem_78 w hq hw (hE i)
    have hv₂ : ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal → ∀ i,
        w.valuation L' (algebraMap L L' (e₂ i)) ≤ 1 := fun w hw i =>
      alg_hom_le_of_number_field_prime_lem w hq hw (h_step_26162 i)
    refine ⟨fun w hw => ⟨?_, ?_⟩, fun w hw => ⟨fun a => aux_sym_6589 w hw (Sum.inr (Sum.inl (Sum.inl a))),
      a₀, ?_⟩, fun j w hw => aux_sym_6589 w hw (Sum.inr (Sum.inl (Sum.inr j))),
      fun w hw => ⟨fun f => aux_sym_6589 w hw (Sum.inr (Sum.inr f)), f₀, ?_⟩⟩
    · refine aux_eq_lem_13679 w ((map_ne_zero _).2 h_step_51377) (hv₂ w hw 0) ?_
      rw [← map_inv₀]
      exact hv₂ w hw 1
    · exact aux_eq_lem_13679 w h_step_41509 (aux_sym_6589 w hw (Sum.inl 0)) (aux_sym_6589 w hw (Sum.inl 1))
    · exact aux_eq_lem_13679 w hx0 (aux_sym_6589 w hw (Sum.inr (Sum.inl (Sum.inl a₀))))
        (aux_sym_6589 w hw (Sum.inl 2))
    · exact aux_eq_lem_13679 w h_step_30850 (aux_sym_6589 w hw (Sum.inr (Sum.inr f₀))) (aux_sym_6589 w hw (Sum.inl 3))
  · have h_step_7959 : ∀ q : ℕ, 0 ≤ Real.log q := fun q => Real.log_natCast_nonneg q
    have s1 := sum_le_of_finset_lem_40
      (s := n.natAbs.primeFactors ∪ Finset.univ.biUnion fun i => finsetDef_381 (e i))
      (t := Finset.univ.biUnion fun i => finsetDef_381 (e₂ i)) h_step_7959
    have s2 := sum_le_of_finset_lem_40 (s := n.natAbs.primeFactors)
      (t := Finset.univ.biUnion fun i => finsetDef_381 (e i)) h_step_7959
    have aux_sym_7098 := i_union_sum_le_of_finset_lem_6 Finset.univ (fun i => finsetDef_381 (e i)) h_step_7959
    have aux_sym_9858 := i_union_sum_le_of_finset_lem_6 Finset.univ (fun i => finsetDef_381 (e₂ i)) h_step_7959
    have aux_sym_4813 : ∑ q ∈ n.natAbs.primeFactors, Real.log q ≤ Real.log n := by
      have := log_sum_le_lem_57 (Int.natAbs_ne_zero.2 hn.ne')
      rwa [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hn)] at this
    have aux_sym_2697 : ∑ i, ∑ q ∈ finsetDef_381 (e i), Real.log q ≤
        Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ)) * (finrank ℚ L' * (A * T)) := by
      refine (Finset.sum_le_sum fun i _ => (log_sum_le_lem_69 (e i)).trans (heH i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have aux_sym_6329 : ∑ i, ∑ q ∈ finsetDef_381 (e₂ i), Real.log q ≤ 2 * (finrank ℚ L * (A * T)) := by
      refine (Finset.sum_le_sum fun i _ => (log_sum_le_lem_69 (e₂ i)).trans (h_step_18926 i)).trans ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      norm_num
    have h_step_12797 := aux_le_lem_5175 (h_step_31351.trans h_step_5293) h_step_4202 h_step_5986 hwr
      (Nat.cast_nonneg (Fintype.card (Fin 4 ⊕ ((𝒞.θ ⊕ 𝒞.η) ⊕ 𝒞.Φ))))
    have h_step_5113 := mul_le_mul_of_nonneg_right hconst aux_sym_4786
    linarith only [s1, s2, aux_sym_7098, aux_sym_9858, aux_sym_4813, aux_sym_2697, aux_sym_6329, h_step_12797, h_step_5113]

end aux_sym_5167.aux_sym_6953
