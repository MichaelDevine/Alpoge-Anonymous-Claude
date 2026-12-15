module
public import Proofs.WittSubspace.AbelianHeightsMvpolyPoly220
public import Proofs.WittSubspace.Subspace2ExtensionInfPlaceProd

@[expose] public section

noncomputable section

namespace Arithmetic2.AbelianHeights

open NumberField Height Module Polynomial

private lemma log_height_eq_lem_68 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]

private lemma log_height_finrank_eq_lem_8 {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] (z : K) :
    logHeight₁ (algebraMap K F z) = finrank K F * logHeight₁ z := by
  have abelianHeightsDef_556 : (fun i => algebraMap K F (![z, 1] i)) = ![algebraMap K F z, 1] := by
    funext i
    fin_cases i <;> simp
  rw [logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, mulHeight₁_eq_mulHeight,
    mulHeight₁_eq_mulHeight, ← abelianHeightsDef_556, Arithmetic2.Roth.Subspace2.finrank_eq_lem_234, Real.log_pow]

private lemma log_height_log_abs_le_lem_6 {K : Type} [Field K] [NumberField K] {x : K}
    (hx : x ≠ 0) : Real.log |(Algebra.norm ℚ x : ℝ)| ≤ logHeight₁ x := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, NumberField.logHeight₁_eq,
    Real.log_prod (fun w _ => pow_ne_zero _ ((_root_.map_ne_zero _).mpr hx))]
  have hfin : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v x) :=
    finsum_nonneg fun _ => Real.posLog_nonneg
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun w _ => ?_) hfin
  rw [Real.log_pow, Real.posLog_apply]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)

private lemma log_height_log_abs_eq_lem {m : ℤ} (hm : m ≠ 0) :
    logHeight₁ (m : ℚ) = Real.log |(m : ℝ)| := by
  rw [Rat.logHeight₁_eq_log_max]
  have h1 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm
  simp only [Rat.num_intCast, Rat.den_intCast, max_eq_left h1]
  rw [Nat.cast_natAbs, Int.cast_abs]

private lemma log_height_finrank_le_lem_26 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight₁ (Algebra.norm ℚ x) ≤ (2 * finrank ℚ K + 1) * logHeight₁ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [logHeight₁_zero]
  obtain ⟨n, hn, hnle, hint⟩ := exists_nat_le_mulHeight₁ x
  have : NeZero n := ⟨hn⟩
  set N := finrank ℚ K
  set q := Algebra.norm ℚ x with h_step_hyp_4582
  have hq : q ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  let h_step_hyp_7228 : 𝓞 K := ⟨(n : K) * x, hint⟩
  set m := Algebra.norm ℤ h_step_hyp_7228
  have hm : (m : ℚ) = (n : ℚ) ^ N * q := by
    have h1 : ((Algebra.norm ℤ h_step_hyp_7228 : ℤ) : ℚ) = Algebra.norm ℚ ((n : K) * x) :=
      Algebra.coe_norm_int h_step_hyp_7228
    rw [h1, map_mul, show (n : K) = algebraMap ℚ K (n : ℚ) by simp, Algebra.norm_algebraMap]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hm
    exact hq ((mul_eq_zero.mp hm.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hn)))
  have hsplit : q = ((n : ℚ) ^ N)⁻¹ * (m : ℚ) := by
    rw [hm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hn)), one_mul]
  have h_abs_hyp_162 : |(m : ℝ)| = (n : ℝ) ^ N * |(q : ℝ)| := by
    have : (m : ℝ) = (n : ℝ) ^ N * (q : ℝ) := by exact_mod_cast hm
    rw [this, abs_mul, abs_of_pos (pow_pos hnpos _)]
  have h_step_hyp_16228 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have h_log_le_hyp_546 : Real.log |(m : ℝ)| = N * Real.log n + Real.log |(q : ℝ)| := by
    rw [h_abs_hyp_162, Real.log_mul (pow_ne_zero _ hnpos.ne') (abs_ne_zero.mpr h_step_hyp_16228), Real.log_pow]
  have h_card_le_hyp_258 : Real.log n ≤ logHeight₁ x :=
    Real.log_le_log hnpos hnle
  have hq' : Real.log |(q : ℝ)| ≤ logHeight₁ x := log_height_log_abs_le_lem_6 hx
  have h0 : 0 ≤ logHeight₁ x := zero_le_logHeight₁ x
  calc logHeight₁ q ≤ logHeight₁ (((n : ℚ) ^ N)⁻¹) + logHeight₁ (m : ℚ) := by
        rw [hsplit]; exact logHeight₁_mul_le _ _
    _ = N * Real.log n + (N * Real.log n + Real.log |(q : ℝ)|) := by
        rw [logHeight₁_inv, logHeight₁_pow, Rat.logHeight₁_natCast, log_height_log_abs_eq_lem hm0, h_log_le_hyp_546]
    _ ≤ (2 * N + 1) * logHeight₁ x := by
        have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left h_card_le_hyp_258 hN]

private def IsLogHeightFinrankDerivLePred (d : ℕ) (C : ℝ) : ℝ :=
  (d + 1) * (d * (C + Real.log (d + 1)) + d) + d * Real.log (d + 1)

private lemma log_height_finrank_le_of_coeff_lem {K : Type} [Field K] [NumberField K] {d : ℕ}
    (hd : finrank ℚ K ≤ d) {C : ℝ} (hC : 0 ≤ C) (θ : K)
    (hcoeff : ∀ k, logHeight₁ ((minpoly ℚ θ).coeff k) ≤ C * (logHeight₁ θ + 1)) :
    logHeight₁ (aeval θ (derivative (minpoly ℚ θ))) ≤
      IsLogHeightFinrankDerivLePred d C * (logHeight₁ θ + 1) := by
  set p := minpoly ℚ θ
  set h := logHeight₁ θ
  have h0 : 0 ≤ h := zero_le_logHeight₁ θ
  have IsPolyCoeffNatDegLePred6 : p.natDegree ≤ d := (minpoly.natDegree_le θ).trans hd
  have h_finrank_le_hyp_42 : p.derivative.natDegree ≤ d := (natDegree_derivative_le p).trans (by omega)
  set s := Finset.range (p.derivative.natDegree + 1)
  have hs : s.card ≤ d + 1 := by simp only [s, Finset.card_range]; omega
  have hs1 : 1 ≤ s.card := by simp [s]
  have h_log_hyp_282 : 0 ≤ Real.log ((d : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
  have h_step_hyp_59286 : Real.log s.card ≤ Real.log ((d : ℝ) + 1) :=
    Real.log_le_log (by exact_mod_cast hs1) (by exact_mod_cast hs)
  have hdR : (finrank ℚ K : ℝ) ≤ d := by exact_mod_cast hd
  have h_abs_hyp_36 : ∀ k ∈ s, logHeight₁ (p.derivative.coeff k • θ ^ k) ≤
      (d * (C + Real.log (d + 1)) + d) * (h + 1) := by
    intro k hk
    have hk' : k ≤ d := by simp only [s, Finset.mem_range] at hk; omega
    have h_le_hyp_14672 : (k : ℝ) ≤ d := by exact_mod_cast hk'
    have hc : logHeight₁ (p.derivative.coeff k) ≤ C * (h + 1) + Real.log (d + 1) := by
      rw [coeff_derivative]
      have log_height_abs_le_lem : logHeight₁ ((k : ℚ) + 1) = Real.log ((k : ℝ) + 1) := by
        have := Rat.logHeight₁_natCast (k + 1)
        push_cast at this
        exact this
      calc logHeight₁ (p.coeff (k + 1) * ((k : ℚ) + 1))
          ≤ logHeight₁ (p.coeff (k + 1)) + logHeight₁ ((k : ℚ) + 1) := logHeight₁_mul_le _ _
        _ ≤ C * (h + 1) + Real.log (d + 1) := by
          rw [log_height_abs_le_lem]
          gcongr
          exact hcoeff _
    have hc0 : 0 ≤ logHeight₁ (p.derivative.coeff k) := zero_le_logHeight₁ _
    rw [Algebra.smul_def]
    calc logHeight₁ (algebraMap ℚ K (p.derivative.coeff k) * θ ^ k)
        ≤ logHeight₁ (algebraMap ℚ K (p.derivative.coeff k)) + logHeight₁ (θ ^ k) :=
          logHeight₁_mul_le _ _
      _ = finrank ℚ K * logHeight₁ (p.derivative.coeff k) + k * h := by
          rw [log_height_finrank_eq_lem_8, logHeight₁_pow]
      _ ≤ d * (C * (h + 1) + Real.log (d + 1)) + d * h := by
          gcongr
      _ ≤ (d * (C + Real.log (d + 1)) + d) * (h + 1) := by
          have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := d.cast_nonneg
          nlinarith [mul_nonneg core_arithmetic_exists_lem_828 h_log_hyp_282, mul_nonneg (mul_nonneg core_arithmetic_exists_lem_828 h_log_hyp_282) h0]
  have hsum : ∑ k ∈ s, logHeight₁ (p.derivative.coeff k • θ ^ k) ≤
      s.card * ((d * (C + Real.log (d + 1)) + d) * (h + 1)) := by
    have := Finset.sum_le_card_nsmul s _ _ h_abs_hyp_36
    simpa [nsmul_eq_mul] using this
  have hB0 : 0 ≤ (d * (C + Real.log (d + 1)) + d) * (h + 1) := by positivity
  calc logHeight₁ (aeval θ p.derivative)
      = logHeight₁ (∑ k ∈ s, p.derivative.coeff k • θ ^ k) := by rw [aeval_eq_sum_range]
    _ ≤ totalWeight K * Real.log s.card + ∑ k ∈ s, logHeight₁ (p.derivative.coeff k • θ ^ k) :=
        logHeight₁_sum_le _ _
    _ ≤ d * Real.log (d + 1) + (d + 1) * ((d * (C + Real.log (d + 1)) + d) * (h + 1)) := by
        rw [totalWeight_eq_finrank]
        gcongr
        exact hsum.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) hB0)
    _ ≤ IsLogHeightFinrankDerivLePred d C * (h + 1) := by
        unfold IsLogHeightFinrankDerivLePred
        have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := d.cast_nonneg
        nlinarith [mul_nonneg (mul_nonneg core_arithmetic_exists_lem_828 h_log_hyp_282) h0]

private lemma log_height_finrank_le_lem_14 {F : Type} [Field F] [NumberField F] {x : F} {Q : ℝ}
    (hx : logHeight ![(1 : F), x] / finrank ℚ F ≤ Q) : logHeight₁ x ≤ finrank ℚ F * Q := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [log_height_eq_lem_68, div_le_iff₀ hF] at hx
  linarith

private lemma finrank_le_lem_60 (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] :
    finrank ℚ L ≤ finrank ℚ L' ∧ finrank L L' ≤ finrank ℚ L' := by
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have h_finrank_lt_hyp_18 : 0 < finrank ℚ L := Module.finrank_pos
  have h_finrank_lt_hyp_28 : 0 < finrank L L' := Module.finrank_pos
  rw [← Module.finrank_mul_finrank ℚ L L']
  exact ⟨Nat.le_mul_of_pos_right _ h_finrank_lt_hyp_28, Nat.le_mul_of_pos_left _ h_finrank_lt_hyp_18⟩

private lemma log_height_finrank_le_lem_22 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {d : ℕ} (hd : finrank ℚ L' ≤ d) {Q : ℝ} (hQ : 0 ≤ Q) {x : L}
    (hx : logHeight ![(1 : L), x] / finrank ℚ L ≤ Q) :
    (finrank L L' : ℝ) * logHeight₁ x ≤ d * Q := by
  have h_finrank_eq_hyp_28 : (finrank ℚ L : ℝ) * finrank L L' = finrank ℚ L' := by
    exact_mod_cast Module.finrank_mul_finrank ℚ L L'
  have hdR : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hd
  calc (finrank L L' : ℝ) * logHeight₁ x ≤ finrank L L' * (finrank ℚ L * Q) := by
        gcongr; exact log_height_finrank_le_lem_14 hx
    _ = finrank ℚ L' * Q := by rw [← h_finrank_eq_hyp_28]; ring
    _ ≤ d * Q := by gcongr

private lemma witt_subspace_prop_of_log_height_finrank_lem_4 {𝒞 : Cone} {L L' : Type} [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'] {g a d : ℕ} {C Q : ℝ} (hd : finrank ℚ L' ≤ d)
    (hQ : 0 ≤ Q) (E : CoreArithmeticNs3828 𝒞 L L') {t : 𝒞.θ → L} {y : 𝒞.η → L'} (hE : E.IsSumNeZeroPred2 g t y)
    (h_step_hyp_7972 : logHeight ![(1 : L), E.mvpolyPolyDef_720] / finrank ℚ L ≤ Q)
    (hG : logHeight ![(1 : L'), E.G] / finrank ℚ L' ≤ Q)
    (hcoeff : ∀ k, logHeight ![(1 : ℚ), (minpoly ℚ E.mvpolyPolyDef_720).coeff k] ≤
      C * (logHeight ![(1 : L), E.mvpolyPolyDef_720] + 1)) :
    E.polyDerivDef g a ≠ 0 ∧ logHeight₁ (E.polyDerivDef g a) ≤
      g * a * ((2 * d + 1) *
        (IsLogHeightFinrankDerivLePred d (max C 0) * d * (Q + 1) + d * Q)) := by
  set B := IsLogHeightFinrankDerivLePred d (max C 0)
  obtain ⟨h_finrank_le_hyp_120, hrd⟩ := finrank_le_lem_60 L L'
  have hB0 : 0 ≤ B := by
    have := le_max_right C 0
    have h_log_hyp_282 : 0 ≤ Real.log ((d : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
    simp only [B, IsLogHeightFinrankDerivLePred]
    positivity
  have h_coeff_eq_hyp_18 : ∀ k, logHeight₁ ((minpoly ℚ E.mvpolyPolyDef_720).coeff k) ≤
      max C 0 * (logHeight₁ E.mvpolyPolyDef_720 + 1) := by
    intro k
    have h1 := hcoeff k
    rw [log_height_eq_lem_68, log_height_eq_lem_68] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith [zero_le_logHeight₁ E.mvpolyPolyDef_720]))
  have hc := log_height_finrank_le_of_coeff_lem (h_finrank_le_hyp_120.trans hd) (le_max_right _ _) E.mvpolyPolyDef_720 h_coeff_eq_hyp_18
  set c := aeval E.mvpolyPolyDef_720 (derivative (minpoly ℚ E.mvpolyPolyDef_720)) with h_step_hyp_53444
  have hc0 : c ≠ 0 := (Algebra.IsSeparable.isSeparable ℚ E.mvpolyPolyDef_720).aeval_derivative_ne_zero
    (minpoly.aeval ℚ E.mvpolyPolyDef_720)
  have h_prod_ne_zero_hyp : algebraMap L L' c * E.G ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr hc0) hE.2.2.2.1
  refine ⟨pow_ne_zero _ (Algebra.norm_ne_zero_iff.mpr h_prod_ne_zero_hyp), ?_⟩
  unfold CoreArithmeticNs3828.polyDerivDef
  rw [← h_step_hyp_53444, logHeight₁_pow]
  have hnorm := log_height_finrank_le_lem_26 (algebraMap L L' c * E.G)
  have hmul := logHeight₁_mul_le (algebraMap L L' c) E.G
  rw [log_height_finrank_eq_lem_8] at hmul
  have h_finrank_eq_hyp_28 : (finrank ℚ L : ℝ) * finrank L L' = finrank ℚ L' := by
    exact_mod_cast Module.finrank_mul_finrank ℚ L L'
  have hdR : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hd
  have h_finrank_le_hyp_6 : (finrank L L' : ℝ) ≤ d := by exact_mod_cast hrd.trans hd
  have h_step_hyp_16906 := log_height_finrank_le_lem_14 h_step_hyp_7972
  have hrc : (finrank L L' : ℝ) * logHeight₁ c ≤ B * d * (Q + 1) := by
    calc (finrank L L' : ℝ) * logHeight₁ c
        ≤ finrank L L' * (B * (finrank ℚ L * Q + 1)) := by
          gcongr
          exact hc.trans (by gcongr)
      _ = B * (finrank ℚ L' * Q + finrank L L') := by rw [← h_finrank_eq_hyp_28]; ring
      _ ≤ B * (d * Q + d) := by gcongr
      _ = B * d * (Q + 1) := by ring
  have h_eq_hyp_7670 : logHeight₁ E.G ≤ d * Q := (log_height_finrank_le_lem_14 hG).trans (by gcongr)
  have hinner : logHeight₁ (algebraMap L L' c * E.G) ≤ B * d * (Q + 1) + d * Q := by linarith
  have h_log_height_hyp_62 : logHeight₁ (Algebra.norm ℚ (algebraMap L L' c * E.G)) ≤
      (2 * d + 1) * (B * d * (Q + 1) + d * Q) :=
    hnorm.trans (mul_le_mul (by linarith) hinner (zero_le_logHeight₁ _) (by positivity))
  push_cast
  exact mul_le_mul_of_nonneg_left h_log_height_hyp_62 (by positivity)

private lemma log_height_ne_zero_of_finrank_lem {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {d : ℕ} (hd : finrank ℚ L' ≤ d) {Q : ℝ} (hQ : 0 ≤ Q) {x : L}
    (hx0 : x ≠ 0) (hx : logHeight ![(1 : L), x] / finrank ℚ L ≤ Q) :
    Algebra.norm ℚ (algebraMap L L' x) ≠ 0 ∧
      logHeight₁ (Algebra.norm ℚ (algebraMap L L' x)) ≤ (2 * d + 1) * (d * Q) := by
  refine ⟨Algebra.norm_ne_zero_iff.mpr ((_root_.map_ne_zero _).mpr hx0), ?_⟩
  have h1 := log_height_finrank_le_lem_26 (algebraMap L L' x)
  rw [log_height_finrank_eq_lem_8] at h1
  have h3 := log_height_finrank_le_lem_22 hd hQ hx
  have hdR : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hd
  exact h1.trans (mul_le_mul (by linarith) h3 (by positivity) (by positivity))

private lemma witt_subspace_le_lem_1316 {w : ℤ} {a e g k : ℕ} (hw : w = a * ((e : ℤ) - g * k) + 1) :
    (((-w).toNat : ℕ) : ℝ) ≤ a * (e + g * k) + 1 ∧ ((w.toNat : ℕ) : ℝ) ≤ a * (e + g * k) + 1 := by
  have h1 : (0 : ℤ) ≤ a * (g * k) := by positivity
  have h2 : (0 : ℤ) ≤ a * e := by positivity
  have hu : (((-w).toNat : ℕ) : ℤ) ≤ a * (e + g * k) + 1 := by
    rw [Int.toNat_eq_max]
    exact max_le (by rw [hw]; nlinarith) (by positivity)
  have core_arithmetic_eq_lem_15176 : ((w.toNat : ℕ) : ℤ) ≤ a * (e + g * k) + 1 := by
    rw [Int.toNat_eq_max]
    exact max_le (by rw [hw]; nlinarith) (by positivity)
  exact ⟨by exact_mod_cast hu, by exact_mod_cast core_arithmetic_eq_lem_15176⟩

private lemma witt_subspace_le_lem_740 {a a' g e k d B Q T MatrixLinearNs380 u v : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (hg : 0 ≤ g) (he : 0 ≤ e) (hk : 0 ≤ k) (hQ : 0 ≤ Q)
    (val_fld_2864 : 0 ≤ T) (hT : T ≤ (2 * d + 1) * (B * d + d) * (Q + 1)) (h_le_hyp_12544 : 0 ≤ MatrixLinearNs380)
    (h_ne_zero_hyp_1758 : MatrixLinearNs380 ≤ (2 * d + 1) * d * (Q + 1)) (hu : u ≤ a * (e + g * k) + 1)
    (core_arithmetic_eq_lem_15176 : v ≤ a * (e + g * k) + 1) :
    (a' * Q + g * a * T + u * MatrixLinearNs380) + (a' * Q + g * a * T + v * MatrixLinearNs380) ≤
      (2 + 2 * g * ((2 * d + 1) * (B * d + d)) + 2 * ((e + g * k + 1) * ((2 * d + 1) * d))) *
        ((a + a' + 1) * (Q + 1)) := by
  set S := a + a' + 1 with hS
  have hS0 : 0 ≤ S := by positivity
  have core_arithmetic_eq_lem_1284 : a' * Q ≤ S * (Q + 1) :=
    mul_le_mul (by linarith) (by linarith) hQ hS0
  have polynomial_rings_eq_lem_2624 : g * a * T ≤ g * ((2 * d + 1) * (B * d + d)) * (S * (Q + 1)) := by
    calc g * a * T ≤ g * S * ((2 * d + 1) * (B * d + d) * (Q + 1)) := by
          gcongr; linarith
      _ = _ := by ring
  have hW : a * (e + g * k) + 1 ≤ (e + g * k + 1) * S := by
    rw [hS]; nlinarith [mul_nonneg ha' (add_nonneg he (mul_nonneg hg hk))]
  have hu' : u ≤ (e + g * k + 1) * S := hu.trans hW
  have hv' : v ≤ (e + g * k + 1) * S := core_arithmetic_eq_lem_15176.trans hW
  have hu0 : u * MatrixLinearNs380 ≤ (e + g * k + 1) * S * ((2 * d + 1) * d * (Q + 1)) :=
    mul_le_mul hu' h_ne_zero_hyp_1758 h_le_hyp_12544 (by positivity)
  have abs_sum_le_lem_246 : v * MatrixLinearNs380 ≤ (e + g * k + 1) * S * ((2 * d + 1) * d * (Q + 1)) :=
    mul_le_mul hv' h_ne_zero_hyp_1758 h_le_hyp_12544 (by positivity)
  have : (2 + 2 * g * ((2 * d + 1) * (B * d + d)) + 2 * ((e + g * k + 1) * ((2 * d + 1) * d))) *
      (S * (Q + 1)) = 2 * (S * (Q + 1)) + 2 * (g * ((2 * d + 1) * (B * d + d)) * (S * (Q + 1))) +
      2 * ((e + g * k + 1) * S * ((2 * d + 1) * d * (Q + 1))) := by ring
  rw [this]
  linarith


private lemma witt_subspace_prop_of_log_height_finrank_lem_2 {𝒞 : Cone} {g e d : ℕ} {K C₀ MatrixLinearNs1998 : ℝ} {a₀ : 𝒞.θ} {α : 𝒞.A}
    (h_eq_hyp_7304 : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d → ∀ θ : L,
      IntermediateField.adjoin ℚ {θ} = ⊤ →
      ∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ MatrixLinearNs1998 * (logHeight ![(1 : L), θ] + 1))
    (a a' : ℕ) {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    {t : 𝒞.θ → L} {y : 𝒞.η → L'} {D IsMvpolyPolyExistsPred176 : CoreArithmeticNs3828 𝒞 L L'} {n convexMeasureDef_254 : ℤ}
    (h_step_hyp_58940 : 𝒞.IsAbelianHeightsPropPred26 d K a₀ α t y) (hV : D.IsSumNeZeroPred2 g t y) (h_le_hyp_5670 : IsMvpolyPolyExistsPred176.IsSumNeZeroPred2 g t y)
    (h_step_hyp_7972 : logHeight ![(1 : L), D.mvpolyPolyDef_720] / finrank ℚ L ≤ C₀ * (logHeightFinrankDef_4 t + 1))
    (h_log_height_hyp_8 : logHeight ![(1 : L), IsMvpolyPolyExistsPred176.mvpolyPolyDef_720] / finrank ℚ L ≤ C₀ * (logHeightFinrankDef_4 t + 1))
    (hG : logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1))
    (h_step_hyp_45194 : logHeight ![(1 : L'), IsMvpolyPolyExistsPred176.G] / finrank ℚ L' ≤ C₀ * (logHeightFinrankDef_4 t + 1))
    (val_fld_4140 : logHeight ![(1 : L), IsMvpolyPolyExistsPred176.s / D.s] / finrank ℚ L ≤ C₀ * (logHeightFinrankDef_4 t + 1))
    (hn : 0 < n) (hnS : 0 < convexMeasureDef_254) (h_card_le_hyp_258 : Real.log n ≤ C₀ * (logHeightFinrankDef_4 t + 1))
    (h_log_le_hyp_1060 : Real.log convexMeasureDef_254 ≤ C₀ * (logHeightFinrankDef_4 t + 1)) :
    abelianHeightsDef_436 D IsMvpolyPolyExistsPred176 n convexMeasureDef_254 g e a a' ≠ 0 ∧
      logHeight₁ (abelianHeightsDef_436 D IsMvpolyPolyExistsPred176 n convexMeasureDef_254 g e a a') ≤
        (2 + 2 * g * ((2 * d + 1) * (IsLogHeightFinrankDerivLePred d (max MatrixLinearNs1998 0) * d + d)) +
          2 * ((e + g * 𝒞.k₁ + 1) * ((2 * d + 1) * d))) * (max C₀ 0 + 1) * (a + a' + 1) *
          (logHeightFinrankDef_4 t + 1) := by
  have hd : finrank ℚ L' ≤ d := h_step_hyp_58940.1
  have h_finrank_le_hyp_120 : finrank ℚ L ≤ d := (finrank_le_lem_60 L L').1.trans hd
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d := d.cast_nonneg
  have matrix_eq_zero_lem_168 : 0 ≤ logHeightFinrankDef_4 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have h_finrank_lt_hyp_22 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_ne_zero_hyp_604 : 0 ≤ C₀ * (logHeightFinrankDef_4 t + 1) := le_trans (div_nonneg (logHeight_nonneg _) h_finrank_lt_hyp_22.le) h_step_hyp_7972
  obtain ⟨hP0, h_step_hyp_40060⟩ := witt_subspace_prop_of_log_height_finrank_lem_4 (a := a) hd h_ne_zero_hyp_604 D hV h_step_hyp_7972 hG
    (h_eq_hyp_7304 L h_finrank_le_hyp_120 D.mvpolyPolyDef_720 hV.2.1)
  obtain ⟨h_step_hyp_36992, h_step_hyp_8532⟩ := witt_subspace_prop_of_log_height_finrank_lem_4 (a := a) hd h_ne_zero_hyp_604 IsMvpolyPolyExistsPred176 h_le_hyp_5670 h_log_height_hyp_8 h_step_hyp_45194
    (h_eq_hyp_7304 L h_finrank_le_hyp_120 IsMvpolyPolyExistsPred176.mvpolyPolyDef_720 h_le_hyp_5670.2.1)
  obtain ⟨h_le_hyp_6862, hΛ⟩ := log_height_ne_zero_of_finrank_lem (L' := L') hd h_ne_zero_hyp_604
    (div_ne_zero h_le_hyp_5670.2.2.1 hV.2.2.1) val_fld_4140
  obtain ⟨hu, core_arithmetic_eq_lem_15176⟩ := witt_subspace_le_lem_1316 (w := mvpolyPolyDef_838 (𝒞 := 𝒞) g e a) (k := 𝒞.k₁) rfl
  have h_step_hyp_63368 : logHeight₁ (n : ℚ) ≤ C₀ * (logHeightFinrankDef_4 t + 1) := by
    rw [log_height_log_abs_eq_lem hn.ne', abs_of_pos (by exact_mod_cast hn)]; exact h_card_le_hyp_258
  have h_log_height_hyp_18 : logHeight₁ (convexMeasureDef_254 : ℚ) ≤ C₀ * (logHeightFinrankDef_4 t + 1) := by
    rw [log_height_log_abs_eq_lem hnS.ne', abs_of_pos (by exact_mod_cast hnS)]; exact h_log_le_hyp_1060
  generalize hB : IsLogHeightFinrankDerivLePred d (max MatrixLinearNs1998 0) = B at h_step_hyp_40060 h_step_hyp_8532 ⊢
  have hB0 : 0 ≤ B := by
    rw [← hB]
    have := le_max_right MatrixLinearNs1998 0
    have h_log_hyp_282 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
    unfold IsLogHeightFinrankDerivLePred
    positivity
  generalize hQ : C₀ * (logHeightFinrankDef_4 t + 1) = Q at h_ne_zero_hyp_604 h_step_hyp_40060 h_step_hyp_8532 hΛ h_step_hyp_63368 h_log_height_hyp_18
  generalize h_step_hyp_13248 : Algebra.norm ℚ (algebraMap L L' (IsMvpolyPolyExistsPred176.s / D.s)) = Λ at h_le_hyp_6862 hΛ
  have h_step_hyp_53260 : abelianHeightsDef_436 D IsMvpolyPolyExistsPred176 n convexMeasureDef_254 g e a a' =
      (n : ℚ) ^ a' * D.polyDerivDef g a * Λ ^ (-(mvpolyPolyDef_838 (𝒞 := 𝒞) g e a)).toNat /
        ((convexMeasureDef_254 : ℚ) ^ a' * IsMvpolyPolyExistsPred176.polyDerivDef g a * Λ ^ (mvpolyPolyDef_838 (𝒞 := 𝒞) g e a).toNat) := by
    rw [← h_step_hyp_13248]; rfl
  generalize D.polyDerivDef g a = P at hP0 h_step_hyp_40060 h_step_hyp_53260
  generalize IsMvpolyPolyExistsPred176.polyDerivDef g a = MatrixLinearNs1270 at h_step_hyp_36992 h_step_hyp_8532 h_step_hyp_53260
  generalize (-(mvpolyPolyDef_838 (𝒞 := 𝒞) g e a)).toNat = u at hu h_step_hyp_53260
  generalize (mvpolyPolyDef_838 (𝒞 := 𝒞) g e a).toNat = v at core_arithmetic_eq_lem_15176 h_step_hyp_53260
  rw [h_step_hyp_53260]
  have core_arithmetic_le_lem_1142 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have h_ne_zero_hyp_976 : (convexMeasureDef_254 : ℚ) ≠ 0 := by exact_mod_cast hnS.ne'
  refine ⟨div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ core_arithmetic_le_lem_1142) hP0) (pow_ne_zero _ h_le_hyp_6862))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_ne_zero_hyp_976) h_step_hyp_36992) (pow_ne_zero _ h_le_hyp_6862)), ?_⟩
  set T : ℝ := (2 * d + 1) * (B * d * (Q + 1) + d * Q) with hT
  set MatrixLinearNs380 : ℝ := (2 * d + 1) * (d * Q) with h_ne_zero_hyp_1758
  have core_arithmetic_le_lem_6836 : ∀ (m : ℤ) (R : ℚ) (j : ℕ), logHeight₁ (m : ℚ) ≤ Q → logHeight₁ R ≤ g * a * T →
      logHeight₁ ((m : ℚ) ^ a' * R * Λ ^ j) ≤ a' * Q + g * a * T + j * MatrixLinearNs380 := by
    intro m R j hm hR
    calc logHeight₁ ((m : ℚ) ^ a' * R * Λ ^ j)
        ≤ logHeight₁ ((m : ℚ) ^ a' * R) + logHeight₁ (Λ ^ j) := logHeight₁_mul_le _ _
      _ ≤ logHeight₁ ((m : ℚ) ^ a') + logHeight₁ R + logHeight₁ (Λ ^ j) := by
          gcongr; exact logHeight₁_mul_le _ _
      _ = a' * logHeight₁ (m : ℚ) + logHeight₁ R + j * logHeight₁ Λ := by
          rw [logHeight₁_pow, logHeight₁_pow]
      _ ≤ a' * Q + g * a * T + j * MatrixLinearNs380 := by gcongr
  have hnum := core_arithmetic_le_lem_6836 n P u h_step_hyp_63368 h_step_hyp_40060
  have hden := core_arithmetic_le_lem_6836 convexMeasureDef_254 MatrixLinearNs1270 v h_log_height_hyp_18 h_step_hyp_8532
  have val_fld_2864 : 0 ≤ T := by positivity
  have h_le_hyp_12414 : T ≤ (2 * d + 1) * (B * d + d) * (Q + 1) := by
    have h1 : (d : ℝ) * Q ≤ d * (Q + 1) := mul_le_mul_of_nonneg_left (by linarith) core_arithmetic_exists_lem_828
    have : B * d * (Q + 1) + d * Q ≤ (B * d + d) * (Q + 1) := by
      calc B * d * (Q + 1) + d * Q ≤ B * d * (Q + 1) + d * (Q + 1) := by linarith only [h1]
        _ = _ := by ring
    calc T ≤ (2 * d + 1) * ((B * d + d) * (Q + 1)) := by rw [hT]; gcongr
      _ = _ := by ring
  have h_le_hyp_1448 : MatrixLinearNs380 ≤ (2 * d + 1) * d * (Q + 1) := by
    calc MatrixLinearNs380 ≤ (2 * d + 1) * (d * (Q + 1)) := by rw [h_ne_zero_hyp_1758]; gcongr; linarith
      _ = _ := by ring
  have h_eq_hyp_3802 := witt_subspace_le_lem_740 (a := a) (a' := a') (g := g) (e := e) (k := 𝒞.k₁) (d := d)
    (u := u) (v := v) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_ne_zero_hyp_604 val_fld_2864 h_le_hyp_12414 (by positivity) h_le_hyp_1448 hu core_arithmetic_eq_lem_15176
  have h_step_hyp_9322 : Q + 1 ≤ (max C₀ 0 + 1) * (logHeightFinrankDef_4 t + 1) := by
    have : C₀ * (logHeightFinrankDef_4 t + 1) ≤ max C₀ 0 * (logHeightFinrankDef_4 t + 1) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    have hM1 : 1 ≤ logHeightFinrankDef_4 t + 1 := by linarith
    rw [← hQ]
    linarith only [this, hM1]
  have h_le_hyp_5262 : 0 ≤ 2 + 2 * (g : ℝ) * ((2 * d + 1) * (B * d + d)) +
      2 * ((e + g * 𝒞.k₁ + 1) * ((2 * d + 1) * d)) := by positivity
  rw [div_eq_mul_inv]
  calc _ ≤ logHeight₁ ((n : ℚ) ^ a' * P * Λ ^ u) +
        logHeight₁ (((convexMeasureDef_254 : ℚ) ^ a' * MatrixLinearNs1270 * Λ ^ v)⁻¹) := logHeight₁_mul_le _ _
    _ = logHeight₁ ((n : ℚ) ^ a' * P * Λ ^ u) + logHeight₁ ((convexMeasureDef_254 : ℚ) ^ a' * MatrixLinearNs1270 * Λ ^ v) := by
        rw [logHeight₁_inv]
    _ ≤ (a' * Q + g * a * T + u * MatrixLinearNs380) + (a' * Q + g * a * T + v * MatrixLinearNs380) := add_le_add hnum hden
    _ ≤ _ := h_eq_hyp_3802
    _ ≤ _ := by
        have h2 : ((a : ℝ) + a' + 1) * (Q + 1) ≤
            (a + a' + 1) * ((max C₀ 0 + 1) * (logHeightFinrankDef_4 t + 1)) :=
          mul_le_mul_of_nonneg_left h_step_hyp_9322 (by positivity)
        calc _ ≤ _ * ((a + a' + 1) * ((max C₀ 0 + 1) * (logHeightFinrankDef_4 t + 1))) :=
              mul_le_mul_of_nonneg_left h2 h_le_hyp_5262
          _ = _ := by ring

private def wittSubspaceDef_338 (x : ℕ × ℕ) : ℕ :=
  (2 + 2 * x.1 * ((2 * x.1 + 1) *
    (((x.1 + 1) * (x.1 * (x.2 + x.1) + x.1) + x.1 * x.1) * x.1 + x.1)) +
    2 * ((x.1 + x.1 * x.1 + 1) * ((2 * x.1 + 1) * x.1))) * (x.1 + 1)

private lemma log_abs_le_lem_154 : Primrec wittSubspaceDef_338 := by
  unfold wittSubspaceDef_338
  repeat' first
    | exact Primrec.fst
    | exact Primrec.snd
    | exact Primrec.const _
    | refine Primrec.nat_add.comp ?_ ?_
    | refine Primrec.nat_mul.comp ?_ ?_

private lemma log_le_lem_1386 (d : ℕ) : Real.log ((d : ℝ) + 1) ≤ d := by
  have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < d + 1)
  linarith

private lemma witt_subspace_le_lem_1272 {g e d k C₀ N c : ℕ} (hg : g ≤ N) (he : e ≤ N)
    (hd : d ≤ N) (hk : k ≤ N) (hC₀ : C₀ ≤ N) :
    (2 + 2 * (g : ℝ) * ((2 * d + 1) * (IsLogHeightFinrankDerivLePred d (max (c : ℝ) 0) * d + d)) +
        2 * ((e + g * k + 1) * ((2 * d + 1) * d))) * (max (C₀ : ℝ) 0 + 1) ≤
      (wittSubspaceDef_338 (N, c) : ℝ) := by
  have h_eq_hyp_9244 : (g : ℝ) ≤ N := by exact_mod_cast hg
  have heR : (e : ℝ) ≤ N := by exact_mod_cast he
  have hdR : (d : ℝ) ≤ N := by exact_mod_cast hd
  have h_le_hyp_14672 : (k : ℝ) ≤ N := by exact_mod_cast hk
  have h_le_hyp_5770 : (C₀ : ℝ) ≤ N := by exact_mod_cast hC₀
  have h_log_le_hyp_998 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [d.cast_nonneg (α := ℝ)])
  have diff_on_diff_exists_lem_8 : Real.log ((d : ℝ) + 1) ≤ N := (log_le_lem_1386 d).trans hdR
  have hB : IsLogHeightFinrankDerivLePred d (max (c : ℝ) 0) ≤
      ((N : ℝ) + 1) * (N * (c + N) + N) + N * N := by
    rw [max_eq_left (Nat.cast_nonneg c)]
    unfold IsLogHeightFinrankDerivLePred
    gcongr
  have hB0 : 0 ≤ IsLogHeightFinrankDerivLePred d (max (c : ℝ) 0) := by
    rw [max_eq_left (Nat.cast_nonneg c)]
    unfold IsLogHeightFinrankDerivLePred
    positivity
  rw [max_eq_left (Nat.cast_nonneg C₀)]
  unfold wittSubspaceDef_338
  push_cast
  gcongr

theorem computable_eq_lem_482 : IsWittSubspaceEqPred1058 := by
  rintro ⟨F, hFc, hF⟩
  refine ⟨fun N => wittSubspaceDef_338 (N, F N),
    log_abs_le_lem_154.to_comp.comp (Computable.id.pair hFc), ?_⟩
  intro 𝒞 N g e d K C₀ a₀ α hsize hg he hd hK hC₀ a a' L L' _ _ _ _ _ t y D IsMvpolyPolyExistsPred176 n convexMeasureDef_254 h_step_hyp_58940 hV h_le_hyp_5670
    h_step_hyp_7972 h_log_height_hyp_8 hG h_step_hyp_45194 val_fld_4140 hn hnS h_card_le_hyp_258 h_log_le_hyp_1060
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hk, -⟩ := hsize
  have h_eq_hyp_7304 : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d → ∀ θ : L,
      IntermediateField.adjoin ℚ {θ} = ⊤ → ∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤
        (F N : ℝ) * (logHeight ![(1 : L), θ] + 1) := by
    intro L _ _ h_finrank_le_hyp_120 θ hθ
    exact (hF N d hd L h_finrank_le_hyp_120 θ hθ).1
  obtain ⟨h0, hle⟩ := witt_subspace_prop_of_log_height_finrank_lem_2 (e := e) h_eq_hyp_7304 a a' h_step_hyp_58940 hV h_le_hyp_5670 h_step_hyp_7972 h_log_height_hyp_8 hG h_step_hyp_45194 val_fld_4140 hn hnS
    h_card_le_hyp_258 h_log_le_hyp_1060
  refine ⟨h0, hle.trans ?_⟩
  have matrix_eq_zero_lem_168 : 0 ≤ logHeightFinrankDef_4 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hκ := witt_subspace_le_lem_1272 (c := F N) hg he hd hk hC₀
  have ha : (0 : ℝ) ≤ a + a' + 1 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ ha) (by linarith)

end Arithmetic2.AbelianHeights
