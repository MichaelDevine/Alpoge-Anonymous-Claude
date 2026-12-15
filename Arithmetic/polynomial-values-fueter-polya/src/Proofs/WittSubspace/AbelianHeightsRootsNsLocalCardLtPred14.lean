module
public import Proofs.AbelianHeights.AbelianHeightsRootsNsLogHeightFinrank
public import Proofs.WittSubspace.AbelianHeightsNs152FinPlaceIdeal
public import Proofs.CoreArithmetic.AbelianHeightsNs152CoreArithmeticEq
public import Proofs.CoreArithmetic.AbelianHeightsNs152Eq308
public import Proofs.AbelianHeights.AbelianHeightsNs152PrimeSpectrumMem

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeightsRootsNs

open NumberField Height IsDedekindDomain Real Module Arithmetic2.AbelianHeightsNs152

private def IsCardLtPred14 (n : ℕ) : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 < p.2

private lemma card_eq_lem_228 (n : ℕ) : (IsCardLtPred14 n).card = n.choose 2 := by
  classical
  set P := IsCardLtPred14 n
  have hswap : (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1).card = P.card := by
    refine Finset.card_bij (fun p _ => p.swap) (by simp [P, IsCardLtPred14]) (by simp) ?_
    intro p hp
    exact ⟨p.swap, by simpa [P, IsCardLtPred14] using hp, by simp⟩
  have hunion : P ∪ (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1) =
      (Finset.univ : Finset (Fin n)).offDiag := by
    ext p
    simp only [P, IsCardLtPred14, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_offDiag, ne_eq]
    omega
  have hdisj : Disjoint P (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    simp only [P, IsCardLtPred14, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
    omega
  have h2 : P.card * 2 = n * (n - 1) := by
    have := Finset.card_union_of_disjoint hdisj
    rw [hunion, Finset.offDiag_card, hswap, Finset.card_univ, Fintype.card_fin] at this
    rw [Nat.mul_sub, mul_one]
    omega
  rw [Nat.choose_two_right, ← h2, Nat.mul_div_cancel _ two_pos]

section ArtinGaloisMemNs2

variable {L : Type} [Field L] {n : ℕ}

private lemma tot_deg_le_of_supp_prod_lem (v : AbsoluteValue L ℝ) {c : ℝ} (hc : 0 ≤ c)
    (core_arithmetic_eq_lem_15176 : ∀ s t : L, v (s - t) ≤ c * max (v s) (v t)) (β : Fin n → L) {M : ℝ} (prop_fld_1538 : 0 ≤ M)
    (hM : ∀ a, v (β a) ≤ M) :
    v ((∏ a, β a) * ∏ p ∈ IsCardLtPred14 n, (β p.1 - β p.2)) ≤
      c ^ (IsCardLtPred14 n).card * M ^ (n + (IsCardLtPred14 n).card) := by
  rw [map_mul, map_prod, map_prod]
  calc (∏ a, v (β a)) * ∏ p ∈ IsCardLtPred14 n, v (β p.1 - β p.2)
      ≤ (∏ _a : Fin n, M) * ∏ _p ∈ IsCardLtPred14 n, c * M := by
        gcongr with a _ p _
        · exact hM a
        · exact (core_arithmetic_eq_lem_15176 _ _).trans (by gcongr; exact max_le (hM _) (hM _))
    _ = c ^ (IsCardLtPred14 n).card * M ^ (n + (IsCardLtPred14 n).card) := by
        rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin, mul_pow, pow_add]
        ring

private lemma witt_subspace_eq_lem_2332 (v : AbsoluteValue L ℝ) (β : Fin n → L) (Q : L) (E : ℕ) (a₀ : Fin n)
    (h₀ : ∀ a, v (β a) ≤ v (β a₀)) :
    ⨆ a, v ((Q⁻¹ • β ^ E) a) = v (Q⁻¹ * β a₀ ^ E) := by
  have : Nonempty (Fin n) := ⟨a₀⟩
  apply le_antisymm
  · refine ciSup_le fun a => ?_
    simp only [Pi.smul_apply, Pi.pow_apply, smul_eq_mul, map_mul, map_pow]
    gcongr
    exact h₀ a
  · exact le_ciSup_of_le (Finite.bddAbove_range _) a₀ (by simp)

end ArtinGaloisMemNs2

section WittSubspaceNs360

variable {L : Type} [Field L] [NumberField L]

private lemma inf_place_sum_mem_of_fin_place_log_height_lem {n : ℕ} (y : Fin n → L) (a₀ : Fin n) (hy : ∀ a, y a ≠ 0) :
    logHeight y = ∑ w : InfinitePlace L, (w.mult : ℝ) * log (⨆ a, w (y a)) +
      ∑ᶠ v : FinitePlace L, log (⨆ a, v (y a)) := by
  have hy0 : y ≠ 0 := fun h => hy a₀ (by simp [h])
  have hinf : ∀ w : InfinitePlace L, 0 < ⨆ a, w (y a) := fun w =>
    lt_of_lt_of_le (InfinitePlace.pos_iff.2 (hy a₀))
      (le_ciSup (f := fun a => w (y a)) (Finite.bddAbove_range _) a₀)
  have hfin : ∀ v : FinitePlace L, 0 < ⨆ a, v (y a) := fun v =>
    lt_of_lt_of_le (FinitePlace.pos_iff.2 (hy a₀))
      (le_ciSup (f := fun a => v (y a)) (Finite.bddAbove_range _) a₀)
  rw [logHeight_eq_log_mulHeight, NumberField.mulHeight_eq hy0,
    Real.log_mul (Finset.prod_ne_zero_iff.2 fun w _ => (pow_pos (hinf w) _).ne')
      (finprod_induction (0 < ·) one_pos (fun _ _ => mul_pos) hfin).ne',
    Real.log_prod fun w _ => (pow_pos (hinf w) _).ne', log_finprod hfin]
  simp only [Real.log_pow]

private lemma fin_place_ideal_norm_eq_of_prime_spectrum_lem_30 (v : HeightOneSpectrum (𝓞 L)) {z : L} (hz : z ≠ 0) :
    log (FinitePlace.mk v z) = -(valPrimeSpectrumDef_6 v z : ℝ) * logNorm v := by
  have hinv : FinitePlace.mk v z⁻¹ = (FinitePlace.mk v z)⁻¹ := by
    rw [FinitePlace.coe_apply, map_inv₀]; rfl
  rw [← Real.posLog_sub_posLog_inv, ← hinv, witt_subspace_le_lem_448 L v z hz,
    witt_subspace_le_lem_448 L v z⁻¹ (inv_ne_zero hz), core_arithmetic_eq_lem_6854 L v z]
  push_cast
  rw [neg_neg]
  rcases le_total 0 (valPrimeSpectrumDef_6 v z : ℝ) with h | h
  · rw [max_eq_left (by linarith), max_eq_right h]; ring
  · rw [max_eq_right (by linarith), max_eq_left h]; ring

private lemma prime_spectrum_log_ne_zero_lem (v : HeightOneSpectrum (𝓞 L)) : 0 < logNorm v :=
  Real.log_pos (by exact_mod_cast HeightOneSpectrum.one_lt_absNorm v)

private lemma val_iff_lem_470 (v : HeightOneSpectrum (𝓞 L)) {z : L} (hz : z ≠ 0) (e : ℕ) :
    valPrimeSpectrumDef_6 v (z ^ e) = e * valPrimeSpectrumDef_6 v z := by
  induction e with
  | zero => simp [valPrimeSpectrumDef_6]
  | succ e ih => rw [pow_succ, val_eq_lem_308 L v _ _ (pow_ne_zero _ hz) hz, ih]; push_cast; ring

end WittSubspaceNs360

section Local

variable {L : Type} [Field L] [NumberField L] {n : ℕ}

private lemma fin_place_exists_of_prime_spectrum_card_lem [Nonempty (Fin n)] (β : Fin n → L) (hβ : ∀ a, β a ≠ 0) {Q : L} (hQ : Q ≠ 0)
    (h_step_hyp_59266 : Q = (∏ a, β a) * ∏ p ∈ IsCardLtPred14 n, (β p.1 - β p.2)) {E : ℕ}
    (hE : E = n + (IsCardLtPred14 n).card) (v : HeightOneSpectrum (𝓞 L)) :
    ∃ a₀, (∀ a, valPrimeSpectrumDef_6 v (β a₀) ≤ valPrimeSpectrumDef_6 v (β a)) ∧
      log (⨆ a, FinitePlace.mk v ((Q⁻¹ • β ^ E) a)) =
        ((valPrimeSpectrumDef_6 v Q - E * valPrimeSpectrumDef_6 v (β a₀) : ℤ) : ℝ) * logNorm v ∧
      0 ≤ log (⨆ a, FinitePlace.mk v ((Q⁻¹ • β ^ E) a)) := by
  set V := (FinitePlace.mk v).val
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a => V (β a)
  have hsup : ⨆ a, FinitePlace.mk v ((Q⁻¹ • β ^ E) a) = V (Q⁻¹ * β a₀ ^ E) :=
    witt_subspace_eq_lem_2332 V β Q E a₀ ha₀
  have hy : Q⁻¹ * β a₀ ^ E ≠ 0 := mul_ne_zero (inv_ne_zero hQ) (pow_ne_zero _ (hβ a₀))
  refine ⟨a₀, fun a => ?_, ?_, ?_⟩
  · have h := Real.log_le_log (FinitePlace.pos_iff.2 (hβ a)) (ha₀ a)
    change log (FinitePlace.mk v (β a)) ≤ log (FinitePlace.mk v (β a₀)) at h
    rw [fin_place_ideal_norm_eq_of_prime_spectrum_lem_30 v (hβ a), fin_place_ideal_norm_eq_of_prime_spectrum_lem_30 v (hβ a₀)] at h
    have h' : (valPrimeSpectrumDef_6 v (β a₀) : ℝ) ≤ valPrimeSpectrumDef_6 v (β a) := by nlinarith [prime_spectrum_log_ne_zero_lem v]
    exact_mod_cast h'
  · rw [hsup]
    change log (FinitePlace.mk v (Q⁻¹ * β a₀ ^ E)) = _
    rw [fin_place_ideal_norm_eq_of_prime_spectrum_lem_30 v hy, val_eq_lem_308 L v _ _ (inv_ne_zero hQ) (pow_ne_zero _ (hβ a₀)), core_arithmetic_eq_lem_6854 L v Q,
      val_iff_lem_470 v (hβ a₀)]
    push_cast
    ring
  · rw [hsup]
    have core_arithmetic_eq_lem_15176 : ∀ s t : L, V (s - t) ≤ 1 * max (V s) (V t) := fun s t => by
      rw [one_mul, sub_eq_add_neg]
      have h := FinitePlace.add_le (FinitePlace.mk v) s (-t)
      simpa only [FinitePlace.coe_apply, map_neg_eq_map] using h
    have h_mem_hyp_1032 := tot_deg_le_of_supp_prod_lem V zero_le_one core_arithmetic_eq_lem_15176 β (V.nonneg _) ha₀
    rw [← h_step_hyp_59266, one_pow, one_mul, ← hE] at h_mem_hyp_1032
    have h_lt_hyp_742 : 0 < V Q := V.pos hQ
    apply Real.log_nonneg
    rw [map_mul, map_inv₀, map_pow, inv_mul_eq_div, le_div_iff₀ h_lt_hyp_742, one_mul]
    exact h_mem_hyp_1032

omit [NumberField L] in
private lemma card_le_of_inf_place_lem_6 [Nonempty (Fin n)] (β : Fin n → L) (hβ : ∀ a, β a ≠ 0) {Q : L} (hQ : Q ≠ 0)
    (h_step_hyp_59266 : Q = (∏ a, β a) * ∏ p ∈ IsCardLtPred14 n, (β p.1 - β p.2)) {E : ℕ}
    (hE : E = n + (IsCardLtPred14 n).card) (w : InfinitePlace L) :
    -((IsCardLtPred14 n).card * log 2) ≤ log (⨆ a, w ((Q⁻¹ • β ^ E) a)) := by
  set V := w.val
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a => V (β a)
  have hsup : ⨆ a, w ((Q⁻¹ • β ^ E) a) = V (Q⁻¹ * β a₀ ^ E) := witt_subspace_eq_lem_2332 V β Q E a₀ ha₀
  have core_arithmetic_eq_lem_15176 : ∀ s t : L, V (s - t) ≤ 2 * max (V s) (V t) := fun s t => by
    rw [sub_eq_add_neg]
    have h := V.add_le s (-t)
    rw [V.map_neg] at h
    linarith [le_max_left (V s) (V t), le_max_right (V s) (V t)]
  have h_mem_hyp_1032 := tot_deg_le_of_supp_prod_lem V zero_le_two core_arithmetic_eq_lem_15176 β (V.nonneg _) ha₀
  rw [← h_step_hyp_59266, ← hE] at h_mem_hyp_1032
  have h_lt_hyp_742 : 0 < V Q := V.pos hQ
  have hM : 0 < V (β a₀) := V.pos (hβ a₀)
  have diff_on_diff_exists_lem_8 := Real.log_le_log h_lt_hyp_742 h_mem_hyp_1032
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at diff_on_diff_exists_lem_8
  rw [hsup, map_mul, map_inv₀, map_pow, Real.log_mul (by positivity) (by positivity), Real.log_inv,
    Real.log_pow]
  linarith

end Local

private lemma prod_mem_lem_384 {L : Type} [Field L] {k : ℕ} (ρ : Fin (k + 1) → L) (x : L) :
    IsProdLtPred6 ρ x = (∏ a, (x - InjMvpolyPolyStruct ρ a)⁻¹) *
      ∏ p ∈ IsCardLtPred14 (k + 2), ((x - InjMvpolyPolyStruct ρ p.1)⁻¹ - (x - InjMvpolyPolyStruct ρ p.2)⁻¹) := rfl

private lemma artin_galois_eq_lem_4052 (k : ℕ) : k + 2 + (IsCardLtPred14 (k + 2)).card = (k + 3).choose 2 := by
  rw [card_eq_lem_228, Nat.choose_succ_succ (k + 2) 1, Nat.choose_one_right]

theorem witt_subspace_eq_lem_410 : PrimeSpectrumSumStruct := by
  intro L _ _ k ρ x T w hρ hx hw
  set β : Fin (k + 2) → L := fun a => (x - InjMvpolyPolyStruct ρ a)⁻¹
  set Q := IsProdLtPred6 ρ x
  set P := (IsCardLtPred14 (k + 2)).card with h_step_hyp_50862
  set E := k + 2 + P
  have hβ : ∀ a, β a ≠ 0 := fun a =>
    inv_ne_zero fun h => hx (Finset.prod_eq_zero (Finset.mem_univ a) h)
  have h_step_hyp_59266 : Q = (∏ a, β a) * ∏ p ∈ IsCardLtPred14 (k + 2), (β p.1 - β p.2) := prod_mem_lem_384 ρ x
  have hQ : Q ≠ 0 := by
    rw [h_step_hyp_59266]
    refine mul_ne_zero (Finset.prod_ne_zero_iff.2 fun a _ => hβ a)
      (Finset.prod_ne_zero_iff.2 fun p hp => sub_ne_zero.2 fun h => ?_)
    exact (Finset.mem_filter.1 hp).2.ne (hρ.2 (sub_right_injective (inv_injective h)))
  set y : Fin (k + 2) → L := Q⁻¹ • β ^ E with h_step_hyp_12596
  have hy : ∀ a, y a ≠ 0 := fun a => by
    simp only [y, Pi.smul_apply, Pi.pow_apply, smul_eq_mul]
    exact mul_ne_zero (inv_ne_zero hQ) (pow_ne_zero _ (hβ a))
  set D : HeightOneSpectrum (𝓞 L) → ℝ := fun v => log (⨆ a, FinitePlace.mk v (y a))
  have hH : logHeight y = E * logHeightDef_10 ρ x := by
    rw [h_step_hyp_12596, logHeight_smul_eq_logHeight _ (inv_ne_zero hQ), logHeight_pow]
    rfl
  have hsum : logHeight y = ∑ v : InfinitePlace L, (v.mult : ℝ) * log (⨆ a, v (y a)) + ∑ᶠ v, D v := by
    rw [inf_place_sum_mem_of_fin_place_log_height_lem y 0 hy]
    congr 1
    exact (finsum_comp_equiv FinitePlace.equivHeightOneSpectrum.symm
      (f := fun v : FinitePlace L => log (⨆ a, v (y a)))).symm
  have h_mem_hyp_368 : -(P * log 2) * finrank ℚ L ≤
      ∑ v : InfinitePlace L, (v.mult : ℝ) * log (⨆ a, v (y a)) := by
    rw [← InfinitePlace.sum_mult_eq, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (card_le_of_inf_place_lem_6 β hβ hQ h_step_hyp_59266 rfl v) (Nat.cast_nonneg _)
  have hloc := fun v => fin_place_exists_of_prime_spectrum_card_lem β hβ hQ h_step_hyp_59266 (E := E) rfl v
  have hD0 : ∀ v, 0 ≤ D v := fun v => (hloc v).choose_spec.2.2
  have h_le_hyp_2874 : ∀ v ∈ T, (w v : ℝ) * logNorm v ≤ D v := by
    intro v core_arithmetic_eq_lem_15176
    obtain ⟨a₀, artin_galois_exists_of_submodule_matrix_lem, zmodDef_48, -⟩ := hloc v
    have hwv := hw v core_arithmetic_eq_lem_15176 (valPrimeSpectrumDef_6 v (β a₀)) artin_galois_exists_of_submodule_matrix_lem
    rw [← artin_galois_eq_lem_4052 k] at hwv
    change log (⨆ a, FinitePlace.mk v (y a)) ≥ _
    rw [zmodDef_48]
    refine mul_le_mul_of_nonneg_right ?_ (prime_spectrum_log_ne_zero_lem v).le
    exact_mod_cast hwv
  have h_step_hyp_59190 : (Function.support D).Finite := by
    refine ((prime_spectrum_eq_lem_6 L Q hQ).union
      (Set.finite_iUnion fun a => prime_spectrum_eq_lem_6 L (β a) (hβ a))).subset fun v core_arithmetic_eq_lem_15176 => ?_
    obtain ⟨a₀, -, zmodDef_48, -⟩ := hloc v
    by_contra hnot
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_iUnion, not_or, not_exists, not_not] at hnot
    apply core_arithmetic_eq_lem_15176
    change log (⨆ a, FinitePlace.mk v (y a)) = 0
    rw [zmodDef_48, hnot.1, hnot.2 a₀]
    simp
  have hT : ∑ᶠ v ∈ T, (w v : ℝ) * logNorm v ≤ ∑ᶠ v, D v := by
    rw [finsum_mem_def]
    refine finsum_le_finsum (h_step_hyp_59190.subset fun v core_arithmetic_eq_lem_15176 => ?_) h_step_hyp_59190 fun v => ?_
    · by_cases h_step_hyp_43026 : v ∈ T
      · rw [Function.mem_support, Set.indicator_of_mem h_step_hyp_43026] at core_arithmetic_eq_lem_15176
        have h0 : 0 ≤ (w v : ℝ) * logNorm v := mul_nonneg (Nat.cast_nonneg _) (prime_spectrum_log_ne_zero_lem v).le
        exact ((lt_of_le_of_ne h0 (Ne.symm core_arithmetic_eq_lem_15176)).trans_le (h_le_hyp_2874 v h_step_hyp_43026)).ne'
      · exact absurd (Set.indicator_of_notMem h_step_hyp_43026 _) core_arithmetic_eq_lem_15176
    · by_cases h_step_hyp_43026 : v ∈ T
      · rw [Set.indicator_of_mem h_step_hyp_43026]
        exact h_le_hyp_2874 v h_step_hyp_43026
      · rw [Set.indicator_of_notMem h_step_hyp_43026]
        exact hD0 v
  have IsPolyCoeffNatDegLePred6 : ((k + 3).choose 2 : ℝ) = E := by rw [← artin_galois_eq_lem_4052 k]
  have hP : ((k + 2).choose 2 : ℝ) = P := by rw [h_step_hyp_50862, card_eq_lem_228]
  rw [IsPolyCoeffNatDegLePred6, hP]
  linarith

end Arithmetic2.AbelianHeightsRootsNs
