module
public import Proofs.WittVector.WittIntermediateFieldNumberField
public import Proofs.NumberField.NumberFieldPlaceFinrankEq3

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open MvPolynomial NumberField Height Module AuxNs1303 IsDedekindDomain

private lemma log_le_lem_838 (r : ℚ) : Real.log r.den ≤ logHeight ![(1 : ℚ), r] := by
  rw [logHeight_swap, ← logHeight₁_eq_logHeight, Rat.logHeight₁_eq_log_max]
  apply Real.log_le_log (by exact_mod_cast r.den_pos)
  exact_mod_cast le_max_right _ _

private lemma log_le_lem_381 (r : ℚ) :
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

private lemma aux_lem_15150 {ι : Type} [Fintype ι] (r : ι → ℚ) (S : Finset ℕ) (c₀ : ℕ)
    (hS : ∀ q ∈ S, q.Prime)
    (aux_sym_6589 : ∀ q ∈ S, ∀ i, padicValNat q (r i).den ≤ padicValNat q c₀) (B : ℝ)
    (hB : ∀ i, logHeight ![(1 : ℚ), r i] ≤ B) :
    ∃ n : ℕ, 0 < n ∧ (∀ q ∈ S, padicValNat q n ≤ padicValNat q c₀) ∧
      Real.log n ≤ Fintype.card ι * B ∧
      ∀ i, ∃ N : ℤ, (N : ℚ) / n = r i ∧ aux_sym_5167.aux_sym_17 N ≤ (Fintype.card ι + 1) * B := by
  classical
  set n := Finset.univ.lcm (fun i => (r i).den) with hn
  have h_step_52883 : ∀ s : Finset ι, s.lcm (fun i => (r i).den) ≠ 0 := fun s => by
    rw [Ne, Finset.lcm_eq_zero_iff]; simp [Rat.den_ne_zero]
  have aux_sym_1930 : 0 < n := Nat.pos_of_ne_zero (h_step_52883 _)
  have hdvd : ∀ i, (r i).den ∣ n := fun i => Finset.dvd_lcm (Finset.mem_univ i)
  have aux_sym_5417 : Real.log n ≤ Fintype.card ι * B := by
    have hle : n ≤ ∏ i, (r i).den :=
      Nat.le_of_dvd (Finset.prod_pos fun i _ => (r i).den_pos) (Finset.lcm_dvd_prod _ _)
    calc Real.log n ≤ Real.log ((∏ i, (r i).den : ℕ) : ℝ) :=
          Real.log_le_log (by exact_mod_cast aux_sym_1930) (by exact_mod_cast hle)
      _ = ∑ i, Real.log (r i).den := by
          push_cast; rw [Real.log_prod]; intro i _; have := (r i).den_pos; positivity
      _ ≤ ∑ _i : ι, B := Finset.sum_le_sum fun i _ => (log_le_lem_838 _).trans (hB i)
      _ = _ := by simp
  refine ⟨n, aux_sym_1930, ?_, aux_sym_5417, ?_⟩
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
        rw [Nat.factorization_lcm (r a).den_ne_zero (h_step_52883 s), Finsupp.sup_apply]
        exact max_le (by rw [Nat.factorization_def _ hp]; exact aux_sym_6589 q hq a) ih
    rw [← Nat.factorization_def _ hp]; exact key _
  · intro i
    obtain ⟨k, hk⟩ := hdvd i
    have hden : ((r i).den : ℝ) ≠ 0 := by exact_mod_cast (r i).den_ne_zero
    have aux_sym_3331 : (((k : ℤ) * (r i).num : ℤ) : ℝ) = n * (r i : ℝ) := by
      rw [hk, Rat.cast_def]; push_cast; field_simp
    refine ⟨k * (r i).num, ?_, ?_⟩
    · have : ((((k : ℤ) * (r i).num : ℤ) : ℚ) / n : ℚ) = r i := by
        have h_step_33510 : ((r i).den : ℚ) ≠ 0 := by exact_mod_cast (r i).den_ne_zero
        have aux_sym_6142 : (k : ℚ) ≠ 0 := by
          rintro h; simp only [Nat.cast_eq_zero] at h; subst h; simp at hk; omega
        rw [hk]; push_cast
        rw [mul_comm ((r i).den : ℚ), mul_div_mul_left _ _ aux_sym_6142, Rat.num_div_den]
      exact this
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast aux_sym_1930
      have hmax : max 1 |(((k : ℤ) * (r i).num : ℤ) : ℝ)| ≤ n * max 1 |(r i : ℝ)| := by
        rw [aux_sym_3331, abs_mul, abs_of_pos (by linarith : (0 : ℝ) < n)]
        exact max_le (by nlinarith [le_max_left (1 : ℝ) |(r i : ℝ)|])
          (mul_le_mul_of_nonneg_left (le_max_right _ _) (by linarith))
      unfold aux_sym_5167.aux_sym_17
      calc Real.log (max 1 |(((k : ℤ) * (r i).num : ℤ) : ℝ)|)
          ≤ Real.log (n * max 1 |(r i : ℝ)|) := Real.log_le_log (by positivity) hmax
        _ = Real.log n + Real.log (max 1 |(r i : ℝ)|) := by
            rw [Real.log_mul (by positivity) (by positivity)]
        _ ≤ Fintype.card ι * B + B := add_le_add aux_sym_5417 ((log_le_lem_381 _).trans (hB i))
        _ = _ := by ring

private lemma le_of_prime_lem_76 {q : ℕ} [hq : Fact q.Prime] {r : ℚ} {m : ℕ}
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

section h_step_38747

variable {K : Type} [Field K] [NumberField K]

private lemma aux_le_lem_4310 {x : K} (hx : IsIntegral ℤ x)
    (w : HeightOneSpectrum (𝓞 K)) : w.valuation K x ≤ 1 := by
  have : x = algebraMap (𝓞 K) K (⟨x, hx⟩ : 𝓞 K) := rfl
  rw [this]; exact w.valuation_le_one _

private lemma aux_eq_lem_9859 {q m : ℕ} (hq : q.Prime) (hm : ¬ q ∣ m)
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

private lemma aux_lem_33063 {q : ℕ} (k : ℕ) (w : HeightOneSpectrum (𝓞 K))
    (hw : (q : 𝓞 K) ∉ w.asIdeal) : w.valuation K ((q : K) ^ k) = 1 := by
  rw [map_pow, show (q : K) = algebraMap (𝓞 K) K (q : 𝓞 K) by simp, w.valuation_of_algebraMap,
    HeightOneSpectrum.intValuation_eq_one_iff.mpr hw, one_pow]

private lemma exists_of_prime_lem_11 {q : ℕ} (hq : q.Prime) {x : K}
    (hx : ∀ w : HeightOneSpectrum (𝓞 K), (q : 𝓞 K) ∈ w.asIdeal → w.valuation K x ≤ 1) :
    ∃ m : ℕ, ¬ q ∣ m ∧ IsIntegral ℤ ((m : K) * x) := by
  have halg : IsAlgebraic ℤ x :=
    (IsFractionRing.isAlgebraic_iff ℤ ℚ K).mpr (Algebra.IsAlgebraic.isAlgebraic x)
  obtain ⟨y, hy0, hy⟩ := halg.exists_integral_multiple
  obtain ⟨k, m, hm, h_step_50446⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Int.natAbs_ne_zero.mpr hy0) q
    hq.ne_one
  refine ⟨m, hm, ?_⟩
  have hyv : ∀ w : HeightOneSpectrum (𝓞 K), w.valuation K ((y.natAbs : K) * x) ≤ 1 := by
    intro w
    have h := aux_le_lem_4310 hy w
    rw [zsmul_eq_mul] at h
    rcases Int.natAbs_eq y with hy' | hy'
    · rw [hy'] at h; simpa using h
    · rw [hy'] at h; simpa using h
  have hint : ∀ w : HeightOneSpectrum (𝓞 K), w.valuation K ((m : K) * x) ≤ 1 := by
    intro w
    by_cases hw : (q : 𝓞 K) ∈ w.asIdeal
    · rw [map_mul, aux_eq_lem_9859 hq hm w hw, one_mul]; exact hx w hw
    · have h2 := hyv w
      rw [h_step_50446] at h2; push_cast at h2
      rwa [mul_assoc, map_mul, aux_lem_33063 k w hw, one_mul] at h2
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K _ hint
  rw [← hz]; exact z.isIntegral_coe

private lemma le_of_prime_lem_43 {q m : ℕ} (hq : q.Prime) (hm : ¬ q ∣ m) {x : K}
    (hx : IsIntegral ℤ ((m : K) * x)) (w : HeightOneSpectrum (𝓞 K))
    (hw : (q : 𝓞 K) ∈ w.asIdeal) : w.valuation K x ≤ 1 := by
  have h := aux_le_lem_4310 hx w
  rwa [map_mul, aux_eq_lem_9859 hq hm w hw, one_mul] at h

end h_step_38747

private lemma le_of_number_field_alg_hom_lem_4 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {q : ℕ} (hq : q.Prime) {x : L}
    (hx : ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
      w.valuation L' (algebraMap L L' x) ≤ 1)
    (v : HeightOneSpectrum (𝓞 L)) (aux_sym_6589 : (q : 𝓞 L) ∈ v.asIdeal) : v.valuation L x ≤ 1 := by
  obtain ⟨m, hm, hint⟩ := exists_of_prime_lem_11 hq hx
  have : IsIntegral ℤ ((m : L) * x) := by
    rw [← isIntegral_algHom_iff (IsScalarTower.toAlgHom ℤ L L') (algebraMap L L').injective]
    simpa using hint
  exact le_of_prime_lem_43 hq hm this v aux_sym_6589

private lemma poly_eq_lem_193 {K : Type} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) : (minpoly ℚ θ).natDegree = finrank ℚ K := by
  rw [← IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral θ), hθ,
    IntermediateField.finrank_top']

private lemma eq_of_sum_lem_5 {K : Type} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {c c' : Fin (finrank ℚ K) → ℚ}
    (h : ∑ k, (c k : K) * θ ^ (k : ℕ) = ∑ k, (c' k : K) * θ ^ (k : ℕ)) : c = c' := by
  have hli := (linearIndependent_pow (K := ℚ) θ).comp (Fin.cast (poly_eq_lem_193 hθ).symm)
    (Fin.cast_injective _)
  have := Fintype.linearIndependent_iff.mp hli (fun k => c k - c' k) (by
    simp only [Function.comp_apply, Fin.val_cast, sub_smul, Finset.sum_sub_distrib, Rat.smul_def]
    exact sub_eq_zero.mpr h)
  funext k; exact sub_eq_zero.mp (this k)

private lemma coeff_eq_of_number_field_lem {K : Type} [Field K] [NumberField K] (θ : 𝓞 K) (k : ℕ) :
    ((minpoly ℚ (θ : K)).coeff k).den = 1 := by
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ θ.isIntegral_coe, Polynomial.coeff_map]
  simp

private lemma finrank_eq_of_intermediate_field_number_field_lem {K : Type} [Field K] [NumberField K] {θ : K}
    (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) {n : ℤ} {N : Fin (finrank ℚ K) → ℤ}
    (hN : ∀ k, (N k : ℚ) / n = (minpoly ℚ θ).coeff k) :
    minpoly ℚ θ = polySumDef_6 (finrank ℚ K) n N := by
  conv_lhs => rw [(minpoly.monic (Algebra.IsIntegral.isIntegral θ)).as_sum]
  rw [poly_eq_lem_193 hθ, polySumDef_6, ← Fin.sum_univ_eq_sum_range
    (fun k => Polynomial.C ((minpoly ℚ θ).coeff k) * Polynomial.X ^ k)]
  simp only [hN]

private lemma aux_sym_6732 {K : Type} [Field K] [CharZero K] {m : ℕ} {θ : K} {n : ℤ}
    {N : Fin m → ℤ} {c : Fin m → ℚ} {α : K} (hα : α = ∑ k, (c k : K) * θ ^ (k : ℕ))
    (hN : ∀ k, (N k : ℚ) / n = c k) : sumDef_120 θ n N α := by
  rw [sumDef_120, hα]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← hN k]; push_cast; rfl

private lemma aeval_le_lem {K : Type} [Field K] [NumberField K] {σ : Type}
    (w : HeightOneSpectrum (𝓞 K)) (P : MvPolynomial σ ℤ) (x : σ → K)
    (hx : ∀ i, w.valuation K (x i) ≤ 1) : w.valuation K (aeval x P) ≤ 1 := by
  have : aeval x P ∈ (w.valuation K).integer := by
    rw [aeval_def]
    exact eval₂_mem (fun i _ => by rw [eq_intCast]; exact intCast_mem _ _)
      (fun i => (Valuation.mem_integer_iff _ _).mpr (hx i))
  exact this

private lemma finrank_sum_le_of_intermediate_field_lem {K : Type} [Field K] [NumberField K] {S : Finset ℕ} {c₀ : ℕ}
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
  obtain ⟨c, hc, h_step_39626⟩ := hch α
  refine ⟨c, hc, fun k q hq => ?_, h_step_39626⟩
  obtain ⟨c', hc', h_step_8070⟩ := hbc ⟨q, hS q hq⟩ α (hα q hq)
  have hcc : c = c' := eq_of_sum_lem_5 hθ (hc.symm.trans hc')
  have : Fact q.Prime := ⟨hS q hq⟩
  exact (le_of_prime_lem_76 (by rw [hcc]; exact h_step_8070 k)).trans (hidx q hq)

private lemma aux_le_lem_2595 {h C X : ℝ} {f d : ℕ} (hf : 0 < f) (hfd : f ≤ d)
    (hX : 0 ≤ X) (H : h / f ≤ C * X) : h ≤ d * (max C 0 * X) := by
  have hf' : (0 : ℝ) < f := by exact_mod_cast hf
  have h1 : h ≤ (max C 0 * X) * f := by
    rw [div_le_iff₀ hf'] at H
    exact H.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left _ _) hX) hf'.le)
  have h2 : (max C 0 * X) * f ≤ (max C 0 * X) * d :=
    mul_le_mul_of_nonneg_left (by exact_mod_cast hfd) (mul_nonneg (le_max_right _ _) hX)
  linarith

private lemma aux_le_lem_4887 {C Y Y' : ℝ} (hY : 0 ≤ Y) (h_step_16517 : Y ≤ Y') :
    C * Y ≤ max C 0 * Y' :=
  (mul_le_mul_of_nonneg_right (le_max_left _ _) hY).trans
    (mul_le_mul_of_nonneg_left h_step_16517 (le_max_right _ _))

private lemma alg_hom_le_of_number_field_lem {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] (x : L) :
    logHeight ![(1 : L), x] ≤ logHeight ![(1 : L'), algebraMap L L' x] := by
  have aux_sym_8921 : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have h_step_16195 : 0 < finrank ℚ L' := Module.finrank_pos
  have hrel : 1 ≤ finrank L L' :=
    Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at aux_sym_8921; omega
  have aux_sym_6589 : ![(1 : L'), algebraMap L L' x] = algebraMap L L' ∘ ![(1 : L), x] := by
    funext i; fin_cases i <;> simp
  rw [aux_sym_6589, aux_sym_5167.AuxStruct51.finrank_alg_hom_eq_lem_5]
  exact le_mul_of_one_le_left (logHeight_nonneg _) (by exact_mod_cast hrel)

private lemma computable_lem_276 {F : ℕ → ℕ} (hF : Computable F) :
    Computable fun N : ℕ => ((4 + 3 * N) * (N + 1) + 1) * (F N * (2 * N * N + 1)) := by
  have hM : Primrec fun N : ℕ => (4 + 3 * N) * (N + 1) + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp
      (Primrec.nat_add.comp (Primrec.const 4) (Primrec.nat_mul.comp (Primrec.const 3) Primrec.id))
      (Primrec.nat_add.comp Primrec.id (Primrec.const 1))) (Primrec.const 1)
  have hB : Primrec fun N : ℕ => 2 * N * N + 1 :=
    Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)
      Primrec.id) (Primrec.const 1)
  exact Primrec.nat_mul.to_comp.comp hM.to_comp (Primrec.nat_mul.to_comp.comp hF hB.to_comp)

theorem aux_lem_9515 : auxDef_13473 := by
  rintro ⟨aux_sym_10213, -, hBC⟩ ⟨FC, h_step_45528, h_step_34840⟩
  refine ⟨fun N _ => ((4 + 3 * N) * (N + 1) + 1) * (FC N * (2 * N * N + 1)),
    (computable_lem_276 h_step_45528).comp Computable.fst, ?_⟩
  intro 𝒞 N g d K h_step_28893 c₀ a₀ α hsize _ h_step_27621 _ h_step_9554 L L' _ _ _ _ _ t y aux_sym_6401 S hS h_step_52168 hvalid hprim
    h_step_14893 h_step_7003 aux_sym_2202 hG hA
  obtain ⟨-, -, -, -, -, -, h_step_26345, h_step_5579, h_step_16137, -⟩ := hsize
  have hC₁ := h_step_34840 N d h_step_27621
  have hC₂ := hBC N d 0 h_step_27621 (Nat.zero_le _)
  generalize h_step_20361 : ((FC N : ℕ) : ℝ) = C₁ at hC₁
  generalize h_step_47291 : ((h_step_28893 : ℕ) : ℝ) = C₀ at h_step_14893 h_step_7003 aux_sym_2202 hG hA
  set M : ℕ := (4 + Fintype.card 𝒞.θ + Fintype.card 𝒞.η + Fintype.card 𝒞.Φ) * (d + 1) with hM
  beta_reduce
  set aux_sym_9571 : ℕ := ((4 + 3 * N) * (N + 1) + 1) * (FC N * (2 * N * N + 1)) with h_step_36822
  have aux_sym_8921 : finrank ℚ L * finrank L L' = finrank ℚ L' := Module.finrank_mul_finrank ℚ L L'
  have h_step_16195 : 0 < finrank ℚ L' := Module.finrank_pos
  have h_step_25146 : 0 < finrank ℚ L := Module.finrank_pos
  have hrel : 0 < finrank L L' := Nat.pos_of_ne_zero fun h => by rw [h, mul_zero] at aux_sym_8921; omega
  have h_step_55262 : finrank ℚ L' ≤ d := h_step_52168.1
  have h_step_30822 : finrank ℚ L ≤ d := (aux_sym_8921 ▸ Nat.le_mul_of_pos_right _ hrel).trans h_step_55262
  set X := numberFieldFinrankDef_40 t + 1 with h_step_47152
  have hX1 : 1 ≤ X := by
    have : 0 ≤ numberFieldFinrankDef_40 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
    linarith
  have h_step_54353 : 0 ≤ X := by linarith
  set C₀' := max C₀ 0 with h_step_42002
  set C₁' := max C₁ 0 with h_step_53315
  have h_step_4759 : 0 ≤ C₀' := le_max_right _ _
  have h_step_35066 : 0 ≤ C₁' := le_max_right _ _
  have hconst : ((M : ℝ) + 1) * (C₁' * (2 * d * C₀' + 1)) ≤ aux_sym_9571 := by
    have hMN : M ≤ (4 + 3 * N) * (N + 1) := by
      rw [hM]; exact Nat.mul_le_mul (by omega) (by omega)
    have h_step_42784 : C₁' = FC N := by rw [h_step_53315, ← h_step_20361]; exact max_eq_left (Nat.cast_nonneg _)
    have h_step_19356 : C₀' ≤ N := by
      rw [h_step_42002, ← h_step_47291]; exact max_le (by exact_mod_cast h_step_9554) (Nat.cast_nonneg _)
    have h_step_47446 : (d : ℝ) ≤ N := by exact_mod_cast h_step_27621
    have h_step_27883 : (M : ℝ) ≤ (4 + 3 * N) * (N + 1) := by exact_mod_cast hMN
    rw [h_step_42784, h_step_36822]; push_cast
    gcongr
  set T : ℝ := d * (C₀' * X) with hT
  have aux_sym_4786 : 0 ≤ T := mul_nonneg (Nat.cast_nonneg _) (mul_nonneg h_step_4759 h_step_54353)
  obtain ⟨h_step_14508, h_step_19656, -, h_step_41509, -⟩ := hvalid
  obtain ⟨⟨θ, h_step_51760, h_step_22798⟩, ⟨θ', h_step_4452, h_step_39604⟩, h_step_36126⟩ := hprim
  rw [h_step_4452] at h_step_14508 h_step_14893
  rw [h_step_51760] at h_step_19656 h_step_7003
  have h_step_44748 : logHeight ![(1 : L'), (θ' : L')] ≤ T := aux_le_lem_2595 h_step_16195 h_step_55262 h_step_54353 h_step_14893
  have h_step_30856 : logHeight ![(1 : L), (θ : L)] ≤ T := aux_le_lem_2595 h_step_25146 h_step_30822 h_step_54353 h_step_7003
  have h_step_46956 : ∀ v, logHeight ![(1 : L'), aux_sym_6401.aux_sym_296 t y v] ≤ T :=
    fun v => aux_le_lem_2595 h_step_16195 h_step_55262 h_step_54353 (aux_sym_2202 v)
  have hHG : logHeight ![(1 : L'), aux_sym_6401.G] ≤ T := aux_le_lem_2595 h_step_16195 h_step_55262 h_step_54353 hG
  have h_step_15694 : ∀ f, logHeight ![(1 : L'), aux_sym_6401.A f] ≤ T :=
    fun f => aux_le_lem_2595 h_step_16195 h_step_55262 h_step_54353 (hA f)
  have h_step_26661 : ∀ a, logHeight ![(1 : L), aux_sym_6401.s * t a] ≤ T :=
    fun a => (alg_hom_le_of_number_field_lem (L' := L') _).trans (h_step_46956 (Sum.inl a))
  have h_step_29880 : logHeight ![(1 : L'), algebraMap L L' (θ : L)] ≤ T := by
    have aux_sym_6589 : ![(1 : L'), algebraMap L L' (θ : L)] = algebraMap L L' ∘ ![(1 : L), (θ : L)] := by
      funext i; fin_cases i <;> simp
    rw [aux_sym_6589, aux_sym_5167.AuxStruct51.finrank_alg_hom_eq_lem_5]
    calc (finrank L L' : ℝ) * logHeight ![(1 : L), (θ : L)]
        = logHeight ![(1 : L), (θ : L)] * finrank ℚ L * finrank L L' / finrank ℚ L := by
          field_simp
      _ = logHeight ![(1 : L), (θ : L)] / finrank ℚ L * finrank ℚ L' := by
          rw [← aux_sym_8921]; push_cast; ring
      _ ≤ T := by
          have h1 := h_step_7003
          have h2 : logHeight ![(1 : L), (θ : L)] / finrank ℚ L * finrank ℚ L' ≤
              C₀ * X * finrank ℚ L' :=
            mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _)
          have h3 : C₀ * X * finrank ℚ L' ≤ C₀' * X * d :=
            mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) h_step_54353)
              (by exact_mod_cast h_step_55262) (Nat.cast_nonneg _) (mul_nonneg h_step_4759 h_step_54353)
          rw [hT]; linarith
  have h_step_22214 : ∀ q ∈ S, ∀ w : HeightOneSpectrum (𝓞 L'), (q : 𝓞 L') ∈ w.asIdeal →
      w.valuation L' aux_sym_6401.G ≤ 1 := by
    intro q hq w hw
    obtain ⟨aux_sym_8976, h_step_30432, -, h_step_11417⟩ := h_step_36126 q hq
    obtain ⟨f₀, hf₀⟩ := (h_step_11417 w hw).2
    have hW : w.valuation L' (aeval (aux_sym_6401.aux_sym_296 t y) (𝒞.W f₀)) ≤ 1 :=
      aeval_le_lem w _ _ fun v => by
        rcases v with a | j
        · exact (aux_sym_8976 w hw).1 a
        · exact h_step_30432 j w hw
    have hmul : aux_sym_6401.G * aux_sym_6401.omega t y f₀ = aeval (aux_sym_6401.aux_sym_296 t y) (𝒞.W f₀) := by
      rw [aux_sym_10522.omega]; field_simp
    rw [← hmul, map_mul, hf₀, mul_one] at hW
    exact hW
  have h_step_43101 : ∀ a, ∀ q ∈ S, ∀ v : HeightOneSpectrum (𝓞 L), (q : 𝓞 L) ∈ v.asIdeal →
      v.valuation L (aux_sym_6401.s * t a) ≤ 1 :=
    fun a q hq => le_of_number_field_alg_hom_lem_4 (hS q hq) fun w hw => ((h_step_36126 q hq).1 w hw).1 a
  have hbc := (hC₂ L h_step_30822).2 θ h_step_19656
  have hbc' := (hC₂ L' h_step_55262).2 θ' h_step_14508
  have hch := (hC₁ L h_step_30822 (θ : L) h_step_19656).2
  have h_step_21128 := (hC₁ L' h_step_55262 (θ' : L') h_step_14508).2
  obtain ⟨aux_sym_6792, h_step_48520, h_step_51980, h_step_27165⟩ := finrank_sum_le_of_intermediate_field_lem hS h_step_14508 h_step_39604 hbc' h_step_21128
    (algebraMap L L' (θ : L)) fun q hq w hw =>
      aux_le_lem_4310 (θ.isIntegral_coe.algebraMap) w
  choose aux_sym_9065 aux_sym_10160 h_step_43777 h_step_1633 using fun a =>
    finrank_sum_le_of_intermediate_field_lem hS h_step_19656 h_step_22798 hbc hch (aux_sym_6401.s * t a) (h_step_43101 a)
  choose cH h_step_39626 h_step_50324 h_step_14841 using fun j =>
    finrank_sum_le_of_intermediate_field_lem hS h_step_14508 h_step_39604 hbc' h_step_21128 (aux_sym_6401.aux_sym_296 t y (Sum.inr j))
      fun q hq => (h_step_36126 q hq).2.1 j
  obtain ⟨cG, aux_sym_4071, h_step_29656, h_step_13915⟩ := finrank_sum_le_of_intermediate_field_lem hS h_step_14508 h_step_39604 hbc' h_step_21128 aux_sym_6401.G h_step_22214
  choose aux_sym_10311 h_step_54585 h_step_3825 h_step_13941 using fun f =>
    finrank_sum_le_of_intermediate_field_lem hS h_step_14508 h_step_39604 hbc' h_step_21128 (aux_sym_6401.A f) fun q hq => (h_step_36126 q hq).2.2.1 f
  let r : auxDef_11577 𝒞 (finrank ℚ L) (finrank ℚ L') → ℚ :=
    Sum.elim (fun _ => 1) (Sum.elim (fun k => (minpoly ℚ (θ : L)).coeff k)
      (Sum.elim (fun k => (minpoly ℚ (θ' : L')).coeff k) (Sum.elim aux_sym_6792
        (Sum.elim (fun p => aux_sym_9065 p.1 p.2) (Sum.elim (fun p => cH p.1 p.2)
          (Sum.elim cG (fun p => aux_sym_10311 p.1 p.2)))))))
  set B : ℝ := C₁' * (2 * T + 1) with hB
  have hB0 : 0 ≤ B := mul_nonneg h_step_35066 (by linarith)
  have hY : ∀ {h₁ h₂ : ℝ}, 0 ≤ h₁ → 0 ≤ h₂ → h₁ ≤ T → h₂ ≤ T → C₁ * (h₁ + h₂ + 1) ≤ B :=
    fun h_step_29281 h_step_39801 h_step_2467 h_step_30412 => aux_le_lem_4887 (by linarith) (by linarith)
  have aux_sym_6589 : ∀ q ∈ S, ∀ i, padicValNat q (r i).den ≤ padicValNat q c₀ := by
    intro q hq i
    rcases i with _ | k | k | k | ⟨a, k⟩ | ⟨j, k⟩ | k | ⟨f, k⟩
    · simp [r]
    · simp [r, coeff_eq_of_number_field_lem]
    · simp [r, coeff_eq_of_number_field_lem]
    · exact h_step_51980 k q hq
    · exact h_step_43777 a k q hq
    · exact h_step_50324 j k q hq
    · exact h_step_29656 k q hq
    · exact h_step_3825 f k q hq
  have h_step_46061 : ∀ i, logHeight ![(1 : ℚ), r i] ≤ B := by
    intro i
    rcases i with _ | k | k | k | ⟨a, k⟩ | ⟨j, k⟩ | k | ⟨f, k⟩
    · simp only [r, Sum.elim_inl]
      rw [← logHeight₁_eq_logHeight, logHeight₁_one]; exact hB0
    · exact ((hC₁ L h_step_30822 (θ : L) h_step_19656).1 k).trans (by
        have := hY (logHeight_nonneg _) (le_refl 0) h_step_30856 aux_sym_4786
        simpa using this)
    · exact ((hC₁ L' h_step_55262 (θ' : L') h_step_14508).1 k).trans (by
        have := hY (logHeight_nonneg _) (le_refl 0) h_step_44748 aux_sym_4786
        simpa using this)
    · exact (h_step_27165 k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) h_step_44748 h_step_29880)
    · exact (h_step_1633 a k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) h_step_30856 (h_step_26661 a))
    · exact (h_step_14841 j k).trans
        (hY (logHeight_nonneg _) (logHeight_nonneg _) h_step_44748 (h_step_46956 (Sum.inr j)))
    · exact (h_step_13915 k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) h_step_44748 hHG)
    · exact (h_step_13941 f k).trans (hY (logHeight_nonneg _) (logHeight_nonneg _) h_step_44748 (h_step_15694 f))
  obtain ⟨n, aux_sym_1930, h_step_48919, h_step_56121, hN⟩ := aux_lem_15150 r S c₀ hS aux_sym_6589 B h_step_46061
  choose N aux_sym_3331 h_step_13845 using hN
  have h_step_45970 : N (Sum.inl ()) = n := by
    have h := aux_sym_3331 (Sum.inl ())
    have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast aux_sym_1930.ne'
    simp only [r, Sum.elim_inl, div_eq_one_iff_eq hn'] at h
    exact_mod_cast h
  let ζ : AuxNs1303 𝒞 (finrank ℚ L) (finrank ℚ L') → ℤ :=
    Sum.elim (fun p => bif p.1 then 0 else N p.2) 0
  have hden : ζ (den false) = n := h_step_45970
  have h_step_40667 : ∀ i, (ζ (Sum.inl (false, i)) : ℚ) / (ζ (den false) : ℚ) = r i := fun i => by
    rw [hden]; exact_mod_cast aux_sym_3331 i
  have hcard : (Fintype.card (auxDef_11577 𝒞 (finrank ℚ L) (finrank ℚ L')) : ℝ) ≤ M := by
    have : Fintype.card (auxDef_11577 𝒞 (finrank ℚ L) (finrank ℚ L')) ≤ M := by
      simp only [auxDef_11577, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_unit, hM]
      have h1 := Nat.mul_le_mul_left (Fintype.card 𝒞.θ) h_step_30822
      have h2 := Nat.mul_le_mul_left (Fintype.card 𝒞.η) h_step_55262
      have h3 := Nat.mul_le_mul_left (Fintype.card 𝒞.Φ) h_step_55262
      nlinarith
    exact_mod_cast this
  have h_step_26588 : ((Fintype.card (auxDef_11577 𝒞 (finrank ℚ L) (finrank ℚ L')) : ℝ) + 1) * B ≤
      aux_sym_9571 * X := by
    have h_step_44630 : 2 * T + 1 ≤ (2 * d * C₀' + 1) * X := by
      rw [hT]; nlinarith
    have hBX : B ≤ C₁' * (2 * d * C₀' + 1) * X := by
      rw [hB, mul_assoc]; exact mul_le_mul_of_nonneg_left h_step_44630 h_step_35066
    calc _ ≤ ((M : ℝ) + 1) * (C₁' * (2 * d * C₀' + 1) * X) :=
          mul_le_mul (by linarith) hBX hB0 (by positivity)
      _ = ((M : ℝ) + 1) * (C₁' * (2 * d * C₀' + 1)) * X := by ring
      _ ≤ aux_sym_9571 * X := mul_le_mul_of_nonneg_right hconst h_step_54353
  refine ⟨ζ, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hden]; exact_mod_cast aux_sym_1930
  · rw [h_step_4452]; exact finrank_eq_of_intermediate_field_number_field_lem h_step_14508 fun k => h_step_40667 _
  · rw [h_step_51760]; exact finrank_eq_of_intermediate_field_number_field_lem h_step_19656 fun k => h_step_40667 _
  · rw [h_step_4452, h_step_51760]; exact aux_sym_6732 h_step_48520 fun k => h_step_40667 _
  · intro a; rw [h_step_51760]; exact aux_sym_6732 (aux_sym_10160 a) fun k => h_step_40667 _
  · intro j; rw [h_step_4452]; exact aux_sym_6732 (h_step_39626 j) fun k => h_step_40667 _
  · rw [h_step_4452]; exact aux_sym_6732 aux_sym_4071 fun k => h_step_40667 _
  · intro f; rw [h_step_4452]; exact aux_sym_6732 (h_step_54585 f) fun k => h_step_40667 _
  · intro q hq
    rw [hden]
    simpa [padicValInt] using h_step_48919 q hq
  · rw [hden]; push_cast
    calc Real.log n ≤ _ * B := h_step_56121
      _ ≤ (Fintype.card (auxDef_11577 𝒞 (finrank ℚ L) (finrank ℚ L')) + 1) * B :=
          mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB0
      _ ≤ _ := h_step_26588
  · intro l hl
    rcases l with ⟨c', i⟩ | l
    · simp only [aux_sym_107] at hl
      subst hl
      exact (h_step_13845 i).trans h_step_26588
    · exact hl.elim

end aux_sym_5167.aux_sym_6953
