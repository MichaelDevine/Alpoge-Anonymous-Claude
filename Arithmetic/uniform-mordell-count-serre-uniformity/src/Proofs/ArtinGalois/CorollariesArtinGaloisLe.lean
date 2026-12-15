module

public import Proofs.AbelianHeights.CorollariesPrimeSpectrumPrimePart4

@[expose] public section

namespace Corollaries

open AbcStatement IsDedekindDomain NumberField WithZero
open scoped Classical

section h_step_hyp_51628

variable {F L : Type} [Field F] [Field L] [NumberField L] [Algebra F L]
  {w : HeightOneSpectrum (𝓞 L)}

private lemma artin_galois_le_lem_2634 {x : L} (hx : w.valuation L x < 1) :
    w.valuation L x ≤ exp (-1) := by
  rcases eq_or_ne x 0 with rfl | h0
  · simp
  · have h := exp_log ((w.valuation L).ne_zero_iff.mpr h0)
    rw [← h, ← exp_zero, exp_lt_exp] at hx
    rw [← h, exp_le_exp]
    omega

private lemma val_eq_lem_472 {ϖ : L} (h : valPrimeSpectrumDef_6 w ϖ = 1) :
    w.valuation L ϖ = exp (-1) := by
  have h0 : w.valuation L ϖ ≠ 0 := by
    intro h'
    simp [valPrimeSpectrumDef_6, h'] at h
  rw [← exp_log h0]
  unfold valPrimeSpectrumDef_6 at h
  congr 1
  omega

private lemma ideal_lt_lem_12 : (0 : ℤᵐ⁰) < exp (-1) ∧ exp (-1 : ℤ) < 1 := by
  refine ⟨zero_lt_iff.mpr (exp_ne_zero), ?_⟩
  rw [← exp_zero, exp_lt_exp]
  norm_num

private lemma artin_galois_prop_of_ideal_lem_30 {σ : L ≃ₐ[F] L} (hσ : σ ∈ w.asIdeal.inertia Gal(L/F)) :
    IsValPrimeSpectrumLtPred w σ := by
  have key : ∀ a : 𝓞 L, w.valuation L (σ (a : L) - a) < 1 := by
    intro a
    have h := (HeightOneSpectrum.valuation_lt_one_iff_mem (K := L) w (σ • a - a)).mpr (hσ a)
    convert h using 2
    rfl
  intro x hx
  obtain ⟨n, s, hns⟩ := HeightOneSpectrum.exists_primeCompl_mul_eq_of_integer w x hx
  set S : L := algebraMap (𝓞 L) L s with h_step_hyp_43226
  set N : L := algebraMap (𝓞 L) L n with h_step_hyp_57466
  have hS : w.valuation L S = 1 := by
    rw [h_step_hyp_43226, HeightOneSpectrum.valuation_of_algebraMap]
    exact (w.intValuation_eq_one_iff_mem_primeCompl s).mpr s.prop
  have h_val_hyp_12 : w.valuation L (σ S - S) < 1 := key s
  have h_log_height_hyp_40 : w.valuation L (σ S) = 1 := by
    have e : σ S = S + (σ S - S) := by ring
    rw [e, Valuation.map_add_eq_of_lt_left _ (by rw [hS]; exact h_val_hyp_12), hS]
  have hN : w.valuation L N ≤ 1 := w.valuation_le_one n
  have e1 : σ x * σ S = σ N := by rw [← map_mul, hns]
  have e2 : (σ x - x) * (S * σ S) = (σ N - N) * S - N * (σ S - S) := by
    linear_combination S * e1 - σ S * hns
  have h3 : w.valuation L ((σ N - N) * S - N * (σ S - S)) < 1 := by
    refine (Valuation.map_sub _ _ _).trans_lt (max_lt ?_ ?_)
    · rw [map_mul, hS, mul_one]
      exact key n
    · rw [map_mul]
      calc w.valuation L N * w.valuation L (σ S - S) ≤ 1 * w.valuation L (σ S - S) :=
            by gcongr
        _ < 1 := by rw [one_mul]; exact h_val_hyp_12
  rw [← e2, map_mul, map_mul, hS, h_log_height_hyp_40, mul_one, mul_one] at h3
  exact h3

private lemma val_le_lem_40 {σ : L ≃ₐ[F] L} (hσ : IsValPrimeSpectrumLtPred w σ) {x : L}
    (hx : w.valuation L x ≤ 1) : w.valuation L (σ x) ≤ 1 := by
  have e : σ x = x + (σ x - x) := by ring
  rw [e]
  exact (Valuation.map_add _ _ _).trans (max_le hx (hσ x hx).le)

private lemma val_lt_lem_196 {σ : L ≃ₐ[F] L} (hσ : IsValPrimeSpectrumLtPred w σ) {x : L}
    (hx : w.valuation L x < 1) : w.valuation L (σ x) < 1 := by
  have e : σ x = x + (σ x - x) := by ring
  rw [e]
  exact (Valuation.map_add _ _ _).trans_lt (max_lt hx (hσ x hx.le))

private lemma artin_galois_prop_of_ideal_lem_32 {σ : L ≃ₐ[F] L} (hσ : σ ∈ w.asIdeal.inertia Gal(L/F)) :
    IsValPrimeSpectrumLtPred w σ.symm :=
  artin_galois_prop_of_ideal_lem_30 (inv_mem hσ)

private lemma val_eq_of_ideal_lem_4 {σ : L ≃ₐ[F] L}
    (hσ : σ ∈ w.asIdeal.inertia Gal(L/F)) {ϖ : L} (hϖ : w.valuation L ϖ = exp (-1)) :
    w.valuation L (σ ϖ) = exp (-1) := by
  have hI := artin_galois_prop_of_ideal_lem_30 hσ
  have hI' := artin_galois_prop_of_ideal_lem_32 hσ
  have hq := ideal_lt_lem_12
  have h1 : w.valuation L (σ ϖ) ≤ exp (-1) :=
    artin_galois_le_lem_2634 (val_lt_lem_196 hI (by rw [hϖ]; exact hq.2))
  refine le_antisymm h1 (not_lt.mp fun h2 => ?_)
  have h_ne_zero_hyp_1776 : ϖ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hϖ
    exact exp_ne_zero hϖ.symm
  have hc : w.valuation L (σ ϖ / ϖ) < 1 := by
    rw [map_div₀, hϖ, div_lt_one₀ hq.1]
    exact h2
  have h4 := val_lt_lem_196 hI' hc
  rw [map_div₀, AlgEquiv.symm_apply_apply, map_div₀] at h4
  have h5 : σ.symm ϖ ≠ 0 := by
    intro h0
    exact h_ne_zero_hyp_1776 (by simpa using congrArg σ h0)
  rw [div_lt_one₀ (zero_lt_iff.mpr ((w.valuation L).ne_zero_iff.mpr h5)), hϖ] at h4
  have core_arithmetic_eq_lem_23628 : w.valuation L (σ.symm ϖ) ≤ exp (-1) :=
    artin_galois_le_lem_2634 (val_lt_lem_196 hI' (by rw [hϖ]; exact hq.2))
  exact absurd (h4.trans_le core_arithmetic_eq_lem_23628) (lt_irrefl _)

private lemma val_le_of_ideal_lem_2 {σ : L ≃ₐ[F] L}
    (hσ : σ ∈ w.asIdeal.inertia Gal(L/F)) {ϖ : L} (hϖ : w.valuation L ϖ = exp (-1)) (k : ℕ)
    {x : L} (hx : w.valuation L x ≤ exp (-1) ^ k) : w.valuation L (σ x) ≤ exp (-1) ^ k := by
  have hq := ideal_lt_lem_12
  have h_ne_zero_hyp_1776 : ϖ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hϖ
    exact exp_ne_zero hϖ.symm
  have hu : w.valuation L (x / ϖ ^ k) ≤ 1 := by
    rw [map_div₀, map_pow, hϖ, div_le_one₀ (pow_pos hq.1 k)]
    exact hx
  have e : x = x / ϖ ^ k * ϖ ^ k := by field_simp
  rw [e, map_mul, map_pow, map_mul, map_pow, val_eq_of_ideal_lem_4 hσ hϖ]
  calc w.valuation L (σ (x / ϖ ^ k)) * exp (-1) ^ k ≤ 1 * exp (-1) ^ k :=
        by gcongr; exact val_le_lem_40 (artin_galois_prop_of_ideal_lem_30 hσ) hu
    _ = exp (-1) ^ k := one_mul _


private lemma artin_galois_eq_of_ideal_val_lem {σ : L ≃ₐ[F] L}
    (hσ : σ ∈ w.asIdeal.inertia Gal(L/F)) {ϖ : L} (hϖ : w.valuation L ϖ = exp (-1))
    (hc : w.valuation L (σ ϖ - ϖ) < exp (-1)) {m : ℕ} (hm : σ ^ m = 1)
    (hm1 : w.valuation L (m : L) = 1) : σ = 1 := by
  have hq := ideal_lt_lem_12
  have hI := artin_galois_prop_of_ideal_lem_30 hσ
  have h_ne_zero_hyp_1776 : ϖ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at hϖ
    exact exp_ne_zero hϖ.symm
  have hc1 : w.valuation L (σ ϖ / ϖ - 1) < 1 := by
    have e : σ ϖ / ϖ - 1 = (σ ϖ - ϖ) / ϖ := by field_simp
    rw [e, map_div₀, hϖ, div_lt_one₀ hq.1]
    exact hc
  have hcle : w.valuation L (σ ϖ / ϖ) ≤ 1 := by
    have e : σ ϖ / ϖ = 1 + (σ ϖ / ϖ - 1) := by ring
    rw [e]
    exact (Valuation.map_add _ _ _).trans (max_le (by simp) hc1.le)
  have h_le_hyp_6536 : ∀ k : ℕ, w.valuation L ((σ ϖ / ϖ) ^ k - 1) < 1 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : (σ ϖ / ϖ) ^ (k + 1) - 1 = σ ϖ / ϖ * ((σ ϖ / ϖ) ^ k - 1) + (σ ϖ / ϖ - 1) := by ring
      rw [e]
      refine (Valuation.map_add _ _ _).trans_lt (max_lt ?_ hc1)
      rw [map_mul]
      calc w.valuation L (σ ϖ / ϖ) * w.valuation L ((σ ϖ / ϖ) ^ k - 1)
          ≤ 1 * w.valuation L ((σ ϖ / ϖ) ^ k - 1) := by gcongr
        _ < 1 := by rw [one_mul]; exact ih
  have core_arithmetic_prop_lem_2390 : ∀ (n : ℕ) (z : L), w.valuation L z ≤ exp (-1) ^ n →
      w.valuation L (σ z - z) ≤ exp (-1) ^ (n + 1) := by
    intro n z hz
    have hu : w.valuation L (z / ϖ ^ n) ≤ 1 := by
      rw [map_div₀, map_pow, hϖ, div_le_one₀ (pow_pos hq.1 n)]
      exact hz
    have h_step_hyp_52930 : w.valuation L (σ (z / ϖ ^ n) - z / ϖ ^ n) ≤ exp (-1) :=
      artin_galois_le_lem_2634 (hI _ hu)
    have e : σ z - z = ϖ ^ n * ((σ ϖ / ϖ) ^ n * (σ (z / ϖ ^ n) - z / ϖ ^ n) +
        ((σ ϖ / ϖ) ^ n - 1) * (z / ϖ ^ n)) := by
      have e1 : σ z = (σ ϖ) ^ n * σ (z / ϖ ^ n) := by
        rw [← map_pow, ← map_mul]
        congr 1
        field_simp
      rw [e1, div_pow]
      generalize σ (z / ϖ ^ n) = u
      field_simp
      ring
    rw [e, map_mul, map_pow, hϖ, pow_succ]
    gcongr
    refine (Valuation.map_add _ _ _).trans (max_le ?_ ?_)
    · rw [map_mul, map_pow]
      calc w.valuation L (σ ϖ / ϖ) ^ n * w.valuation L (σ (z / ϖ ^ n) - z / ϖ ^ n)
          ≤ 1 * exp (-1) := by
            gcongr
            exact pow_le_one₀ zero_le hcle
        _ = exp (-1) := one_mul _
    · rw [map_mul]
      calc w.valuation L ((σ ϖ / ϖ) ^ n - 1) * w.valuation L (z / ϖ ^ n) ≤ exp (-1) * 1 := by
            gcongr
            exact artin_galois_le_lem_2634 (h_le_hyp_6536 n)
        _ = exp (-1) := mul_one _
  have core_arithmetic_prop_lem_2588 : ∀ (n : ℕ) (z : L), w.valuation L z ≤ exp (-1) ^ n →
      ∀ j : ℕ, w.valuation L ((σ ^ j) z - z) ≤ exp (-1) ^ (n + 1) := by
    intro n z hz j
    induction j with
    | zero => simp
    | succ j ih =>
      have e : (σ ^ (j + 1)) z - z = σ ((σ ^ j) z - z) + (σ z - z) := by
        rw [pow_succ', AlgEquiv.mul_apply, map_sub]
        ring
      rw [e]
      exact (Valuation.map_add _ _ _).trans
        (max_le (val_le_of_ideal_lem_2 hσ hϖ _ ih) (core_arithmetic_prop_lem_2390 n z hz))
  have step3 : ∀ n : ℕ, (∀ y : L, w.valuation L y ≤ 1 →
      w.valuation L (σ y - y) ≤ exp (-1) ^ n) →
      ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (σ y - y) ≤ exp (-1) ^ (n + 1) := by
    intro n hn y hy
    have hD := hn y hy
    have hj : ∀ j : ℕ, w.valuation L ((σ ^ j) y - y - j * (σ y - y)) ≤ exp (-1) ^ (n + 1) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        have e : (σ ^ (j + 1)) y - y - ((j + 1 : ℕ) : L) * (σ y - y) =
            ((σ ^ j) (σ y - y) - (σ y - y)) + ((σ ^ j) y - y - j * (σ y - y)) := by
          rw [pow_succ, AlgEquiv.mul_apply, map_sub]
          push_cast
          ring
        rw [e]
        exact (Valuation.map_add _ _ _).trans (max_le (core_arithmetic_prop_lem_2588 n _ hD j) ih)
    have h := hj m
    rw [hm, AlgEquiv.one_apply, sub_self, zero_sub, Valuation.map_neg, map_mul, hm1,
      one_mul] at h
    exact h
  have core_arithmetic_eq_lem_7230 : ∀ n : ℕ, ∀ y : L, w.valuation L y ≤ 1 →
      w.valuation L (σ y - y) ≤ exp (-1) ^ (n + 1) := by
    intro n
    induction n with
    | zero =>
      intro y hy
      rw [zero_add, pow_one]
      exact artin_galois_le_lem_2634 (hI y hy)
    | succ n ih => exact step3 (n + 1) ih
  have hfix : ∀ y : L, w.valuation L y ≤ 1 → σ y = y := by
    intro y hy
    by_contra coeff_ne_zero_of_val_lem
    have h0 : w.valuation L (σ y - y) ≠ 0 :=
      (w.valuation L).ne_zero_iff.mpr (sub_ne_zero.mpr coeff_ne_zero_of_val_lem)
    set k := log (w.valuation L (σ y - y))
    have h1 := core_arithmetic_eq_lem_7230 k.natAbs y hy
    rw [← exp_log h0, ← exp_nsmul, exp_le_exp] at h1
    simp only [smul_neg, nsmul_eq_mul, mul_one] at h1
    omega
  ext y
  rw [AlgEquiv.one_apply]
  by_cases hy : w.valuation L y ≤ 1
  · exact hfix y hy
  · have hy' : w.valuation L y⁻¹ ≤ 1 := by
      rw [map_inv₀]
      exact inv_le_one_of_one_le₀ (not_le.mp hy).le
    have h := hfix y⁻¹ hy'
    rw [map_inv₀] at h
    exact inv_inj.mp h

private lemma val_le_lem_128 (n : ℕ) : w.valuation L (n : L) ≤ 1 := by
  simpa using w.valuation_le_one (K := L) (n : 𝓞 L)

private lemma val_eq_of_ideal_lem_2 {σ : L ≃ₐ[F] L} (hσ : σ ∈ w.asIdeal.inertia Gal(L/F))
    {ϖ : L} (hϖ : w.valuation L ϖ = exp (-1)) : w.valuation L (σ ϖ / ϖ) = 1 := by
  rw [map_div₀, val_eq_of_ideal_lem_4 hσ hϖ, hϖ, div_self exp_ne_zero]

private noncomputable def valIdealValDef {ϖ : L} (hϖ : w.valuation L ϖ = exp (-1))
    (σ : w.asIdeal.inertia Gal(L/F)) : (w.valuation L).valuationSubring :=
  ⟨(σ : L ≃ₐ[F] L) ϖ / ϖ, (val_eq_of_ideal_lem_2 σ.2 hϖ).le⟩

private noncomputable def idealValValDef {ϖ : L} (hϖ : w.valuation L ϖ = exp (-1)) :
    w.asIdeal.inertia Gal(L/F) →*
      (IsLocalRing.ResidueField (w.valuation L).valuationSubring)ˣ where
  toFun σ := Units.mk0 (IsLocalRing.residue _ (valIdealValDef hϖ σ)) (by
    rw [ne_eq, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    exact (val_eq_of_ideal_lem_2 σ.2 hϖ).not_lt)
  map_one' := by
    have h_ne_zero_hyp_1776 : ϖ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hϖ
      exact exp_ne_zero hϖ.symm
    ext
    rw [Units.val_mk0, Units.val_one, ← map_one (IsLocalRing.residue _)]
    congr 1
    ext
    simp [valIdealValDef, div_self h_ne_zero_hyp_1776]
  map_mul' σ τ := by
    have h_ne_zero_hyp_1776 : ϖ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at hϖ
      exact exp_ne_zero hϖ.symm
    ext
    rw [Units.val_mk0, Units.val_mul, Units.val_mk0, Units.val_mk0, ← map_mul, ← sub_eq_zero,
      ← map_sub, IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    have h_ne_zero_hyp_814 : (σ : L ≃ₐ[F] L) ϖ ≠ 0 := by
      intro h0
      exact h_ne_zero_hyp_1776 ((σ : L ≃ₐ[F] L).injective (by rw [h0, map_zero]))
    have e : ((valIdealValDef hϖ (σ * τ) - valIdealValDef hϖ σ * valIdealValDef hϖ τ :
        (w.valuation L).valuationSubring) : L) =
        (σ : L ≃ₐ[F] L) ϖ / ϖ * ((σ : L ≃ₐ[F] L) ((τ : L ≃ₐ[F] L) ϖ / ϖ) -
          (τ : L ≃ₐ[F] L) ϖ / ϖ) := by
      simp only [valIdealValDef, Subgroup.coe_mul, AlgEquiv.mul_apply, map_div₀]
      push_cast
      field_simp
    rw [e, map_mul, val_eq_of_ideal_lem_2 σ.2 hϖ, one_mul]
    exact artin_galois_prop_of_ideal_lem_30 σ.2 _ (val_eq_of_ideal_lem_2 τ.2 hϖ).le

private lemma val_eq_of_ideal_lem {ϖ : L} (hϖ : w.valuation L ϖ = exp (-1))
    (σ : w.asIdeal.inertia Gal(L/F)) :
    ((idealValValDef hϖ σ : (IsLocalRing.ResidueField (w.valuation L).valuationSubring)ˣ) :
      IsLocalRing.ResidueField (w.valuation L).valuationSubring) =
      IsLocalRing.residue _ (valIdealValDef hϖ σ) :=
  rfl

end h_step_hyp_51628

theorem artin_galois_eq_lem_9558 : PrimeSpectrumGaloisIdealStruct2 := by
  intro F L _ _ _ _ _ _ v w d t ϖ h_ideal_hyp_142 core_arithmetic_exists_lem_828 h_deg_hyp_22 ht hdt hcop hϖ
  have h_val_hyp_154 := val_eq_lem_472 hϖ
  have h_ne_zero_hyp_1776 : ϖ ≠ 0 := by
    intro h0
    rw [h0, map_zero] at h_val_hyp_154
    exact exp_ne_zero h_val_hyp_154.symm
  have h_step_hyp_30152 : valPrimeSpectrumDef_6 w (algebraMap F L t) =
      (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) * valPrimeSpectrumDef_6 v t := by
    unfold valPrimeSpectrumDef_6
    rw [← HeightOneSpectrum.valuation_liesOver L v w t, WithZero.log_pow]
    simp
  have hde : d ∣ v.asIdeal.ramificationIdx' w.asIdeal := by
    have h1 : (d : ℤ) ∣ (v.asIdeal.ramificationIdx' w.asIdeal : ℤ) * valPrimeSpectrumDef_6 v t := h_step_hyp_30152 ▸ hdt
    exact Int.natCast_dvd_natCast.mp (hcop.dvd_of_dvd_mul_right h1)
  have hcard : Nat.card (w.asIdeal.inertia Gal(L/F)) = v.asIdeal.ramificationIdx' w.asIdeal := by
    rw [Ideal.card_inertia_eq_ramificationIdxIn v.asIdeal w.asIdeal,
      Ideal.ramificationIdxIn_eq_ramificationIdx v.asIdeal w.asIdeal Gal(L/F),
      Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal w.asIdeal v.ne_bot]
  have det_exists_lem_30 : Nat.Coprime (Nat.card (idealValValDef (F := F) h_val_hyp_154).ker) d := by
    apply Nat.coprime_of_dvd
    intro ℓ hℓ h_le_hyp_4344 h_has_deriv_hyp_8
    have : Fact ℓ.Prime := ⟨hℓ⟩
    obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' ℓ h_le_hyp_4344
    have h_step_hyp_17298 : idealValValDef h_val_hyp_154 x.1 = 1 := x.2
    have hσ : ((x.1 : w.asIdeal.inertia Gal(L/F)) : L ≃ₐ[F] L) ∈ w.asIdeal.inertia Gal(L/F) :=
      x.1.2
    have hc : w.valuation L (((x.1 : w.asIdeal.inertia Gal(L/F)) : L ≃ₐ[F] L) ϖ - ϖ) <
        exp (-1) := by
      have h := congrArg (fun u : (IsLocalRing.ResidueField
        (w.valuation L).valuationSubring)ˣ => Units.val u) h_step_hyp_17298
      simp only [val_eq_of_ideal_lem, Units.val_one] at h
      rw [← map_one (IsLocalRing.residue _), ← sub_eq_zero, ← map_sub,
        IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff] at h
      have e : ((valIdealValDef h_val_hyp_154 x.1 - 1 : (w.valuation L).valuationSubring) : L) =
          (((x.1 : w.asIdeal.inertia Gal(L/F)) : L ≃ₐ[F] L) ϖ - ϖ) / ϖ := by
        simp only [valIdealValDef]
        push_cast
        field_simp
      rw [e, map_div₀, h_val_hyp_154, div_lt_one₀ ideal_lt_lem_12.1] at h
      exact h
    have hm : ((x.1 : w.asIdeal.inertia Gal(L/F)) : L ≃ₐ[F] L) ^ ℓ = 1 := by
      have h := pow_orderOf_eq_one x
      rw [hx] at h
      have h' := congrArg (fun y : (idealValValDef (F := F) h_val_hyp_154).ker =>
        ((y.1 : w.asIdeal.inertia Gal(L/F)) : L ≃ₐ[F] L)) h
      simpa using h'
    have hm1 : w.valuation L (ℓ : L) = 1 := by
      obtain ⟨r, hr⟩ := h_has_deriv_hyp_8
      have h := h_deg_hyp_22
      rw [hr, Nat.cast_mul, map_mul] at h
      refine le_antisymm (val_le_lem_128 ℓ) ?_
      calc (1 : ℤᵐ⁰) = w.valuation L (ℓ : L) * w.valuation L (r : L) := h.symm
        _ ≤ w.valuation L (ℓ : L) * 1 := by gcongr; exact val_le_lem_128 r
        _ = w.valuation L (ℓ : L) := mul_one _
    have h1 := artin_galois_eq_of_ideal_val_lem hσ h_val_hyp_154 hc hm hm1
    have hx1 : x = 1 := Subtype.ext (Subtype.ext h1)
    rw [hx1, orderOf_one] at hx
    exact hℓ.one_lt.ne hx
  have hdr : d ∣ Nat.card (idealValValDef (F := F) h_val_hyp_154).range := by
    have h1 := Subgroup.card_mul_index (idealValValDef (F := F) h_val_hyp_154).ker
    rw [Subgroup.index_ker, hcard] at h1
    exact det_exists_lem_30.symm.dvd_of_dvd_mul_left (h1 ▸ hde)
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_orderOf_eq_natCard.mp
    (inferInstance : IsCyclic (idealValValDef (F := F) h_val_hyp_154).range)
  have hg0 : orderOf g ≠ 0 := by
    rw [hg]
    exact Nat.card_pos.ne'
  have hgd : orderOf (g ^ (orderOf g / d)) = d := orderOf_pow_orderOf_div hg0 (hg ▸ hdr)
  obtain ⟨τ, hτ⟩ := (g ^ (orderOf g / d)).2
  have hθ : orderOf (idealValValDef (F := F) h_val_hyp_154 τ) = d := by
    rw [hτ, Subgroup.orderOf_coe]
    exact hgd
  have hres : ∀ i : ℕ, (idealValValDef (F := F) h_val_hyp_154 τ) ^ i = 1 ↔
      w.valuation L ((((τ : w.asIdeal.inertia Gal(L/F)) : L ≃ₐ[F] L) ϖ / ϖ) ^ i - 1) < 1 := by
    intro i
    rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_one, val_eq_of_ideal_lem, ← map_pow,
      ← map_one (IsLocalRing.residue _), ← sub_eq_zero, ← map_sub,
      IsLocalRing.residue_eq_zero_iff, Valuation.mem_maximalIdeal_iff]
    simp [valIdealValDef]
  refine ⟨(τ : L ≃ₐ[F] L), (τ : L ≃ₐ[F] L) ϖ / ϖ, artin_galois_prop_of_ideal_lem_30 τ.2,
    (hres d).mp (hθ ▸ pow_orderOf_eq_one _), ?_, ?_⟩
  · intro i matrix_linear_eq_zero_lem_1390 coreArithmeticDef_2274
    have coeff_ne_zero_of_val_lem : (idealValValDef (F := F) h_val_hyp_154 τ) ^ i ≠ 1 :=
      pow_ne_one_of_lt_orderOf matrix_linear_eq_zero_lem_1390.ne' (hθ ▸ coreArithmeticDef_2274)
    rw [Ne, hres] at coeff_ne_zero_of_val_lem
    refine le_antisymm ?_ (not_lt.mp coeff_ne_zero_of_val_lem)
    refine (Valuation.map_sub _ _ _).trans (max_le ?_ (by simp))
    rw [map_pow, val_eq_of_ideal_lem_2 τ.2 h_val_hyp_154, one_pow]
  · have e : (τ : L ≃ₐ[F] L) ϖ - (τ : L ≃ₐ[F] L) ϖ / ϖ * ϖ = 0 := by
      rw [div_mul_cancel₀ _ h_ne_zero_hyp_1776, sub_self]
    rw [e, map_zero]
    exact zero_lt_iff.mpr ((w.valuation L).ne_zero_iff.mpr h_ne_zero_hyp_1776)


end Corollaries
