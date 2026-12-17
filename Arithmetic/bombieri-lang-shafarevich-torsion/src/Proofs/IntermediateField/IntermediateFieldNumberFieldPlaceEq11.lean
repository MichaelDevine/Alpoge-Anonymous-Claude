module
public import Proofs.WittVector.WittIntermediateFieldNumberField
public import Proofs.NumberField.NumberFieldPlaceFinrankEq12

@[expose] public section

noncomputable section

namespace aux_sym_5167.aux_sym_6953

open NumberField Height Module Polynomial

private lemma eq_of_number_field_lem_66 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight ![(1 : K), x] = logHeight₁ x := by
  rw [logHeight₁_eq_logHeight, logHeight_swap]

private lemma finrank_alg_hom_eq_of_number_field_lem_2 {K F : Type} [Field K] [NumberField K] [Field F]
    [NumberField F] [Algebra K F] (z : K) :
    logHeight₁ (algebraMap K F z) = finrank K F * logHeight₁ z := by
  have aux_sym_7047 : (fun i => algebraMap K F (![z, 1] i)) = ![algebraMap K F z, 1] := by
    funext i
    fin_cases i <;> simp
  rw [logHeight₁_eq_log_mulHeight₁, logHeight₁_eq_log_mulHeight₁, mulHeight₁_eq_mulHeight,
    mulHeight₁_eq_mulHeight, ← aux_sym_7047, aux_sym_5167.AuxNs191.AuxNs380.finrank_alg_hom_eq_lem_13, Real.log_pow]

private lemma norm_log_le_lem_3 {K : Type} [Field K] [NumberField K] {x : K}
    (hx : x ≠ 0) : Real.log |(Algebra.norm ℚ x : ℝ)| ≤ logHeight₁ x := by
  rw [← Rat.cast_abs, ← InfinitePlace.prod_eq_abs_norm, NumberField.logHeight₁_eq,
    Real.log_prod (fun w _ => pow_ne_zero _ ((_root_.map_ne_zero _).mpr hx))]
  have hfin : 0 ≤ ∑ᶠ v : FinitePlace K, Real.posLog (v x) :=
    finsum_nonneg fun _ => Real.posLog_nonneg
  refine le_add_of_le_of_nonneg (Finset.sum_le_sum fun w _ => ?_) hfin
  rw [Real.log_pow, Real.posLog_apply]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (Nat.cast_nonneg _)

private lemma aux_eq_lem_5634 {m : ℤ} (hm : m ≠ 0) :
    logHeight₁ (m : ℚ) = Real.log |(m : ℝ)| := by
  rw [Rat.logHeight₁_eq_log_max]
  have h1 : 1 ≤ m.natAbs := Int.natAbs_pos.mpr hm
  simp only [Rat.num_intCast, Rat.den_intCast, max_eq_left h1]
  rw [Nat.cast_natAbs, Int.cast_abs]

private lemma finrank_norm_le_of_number_field_lem_6 {K : Type} [Field K] [NumberField K] (x : K) :
    logHeight₁ (Algebra.norm ℚ x) ≤ (2 * finrank ℚ K + 1) * logHeight₁ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [logHeight₁_zero]
  obtain ⟨n, hn, hnle, hint⟩ := exists_nat_le_mulHeight₁ x
  have : NeZero n := ⟨hn⟩
  set N := finrank ℚ K
  set q := Algebra.norm ℚ x with h_step_4024
  have hq : q ≠ 0 := Algebra.norm_ne_zero_iff.mpr hx
  let h_step_6340 : 𝓞 K := ⟨(n : K) * x, hint⟩
  set m := Algebra.norm ℤ h_step_6340
  have hm : (m : ℚ) = (n : ℚ) ^ N * q := by
    have h1 : ((Algebra.norm ℤ h_step_6340 : ℤ) : ℚ) = Algebra.norm ℚ ((n : K) * x) :=
      Algebra.coe_norm_int h_step_6340
    rw [h1, map_mul, show (n : K) = algebraMap ℚ K (n : ℚ) by simp, Algebra.norm_algebraMap]
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hm0 : m ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero] at hm
    exact hq ((mul_eq_zero.mp hm.symm).resolve_left (pow_ne_zero _ (by exact_mod_cast hn)))
  have hsplit : q = ((n : ℚ) ^ N)⁻¹ * (m : ℚ) := by
    rw [hm, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by exact_mod_cast hn)), one_mul]
  have h_step_53201 : |(m : ℝ)| = (n : ℝ) ^ N * |(q : ℝ)| := by
    have : (m : ℝ) = (n : ℝ) ^ N * (q : ℝ) := by exact_mod_cast hm
    rw [this, abs_mul, abs_of_pos (pow_pos hnpos _)]
  have h_step_14299 : (q : ℝ) ≠ 0 := by exact_mod_cast hq
  have h_step_27957 : Real.log |(m : ℝ)| = N * Real.log n + Real.log |(q : ℝ)| := by
    rw [h_step_53201, Real.log_mul (pow_ne_zero _ hnpos.ne') (abs_ne_zero.mpr h_step_14299), Real.log_pow]
  have h_step_31351 : Real.log n ≤ logHeight₁ x :=
    Real.log_le_log hnpos hnle
  have hq' : Real.log |(q : ℝ)| ≤ logHeight₁ x := norm_log_le_lem_3 hx
  have h0 : 0 ≤ logHeight₁ x := zero_le_logHeight₁ x
  calc logHeight₁ q ≤ logHeight₁ (((n : ℚ) ^ N)⁻¹) + logHeight₁ (m : ℚ) := by
        rw [hsplit]; exact logHeight₁_mul_le _ _
    _ = N * Real.log n + (N * Real.log n + Real.log |(q : ℝ)|) := by
        rw [logHeight₁_inv, logHeight₁_pow, Rat.logHeight₁_natCast, aux_eq_lem_5634 hm0, h_step_27957]
    _ ≤ (2 * N + 1) * logHeight₁ x := by
        have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
        nlinarith [mul_le_mul_of_nonneg_left h_step_31351 hN]

private def logDef_45 (d : ℕ) (C : ℝ) : ℝ :=
  (d + 1) * (d * (C + Real.log (d + 1)) + d) + d * Real.log (d + 1)

private lemma aeval_le_of_coeff_lem_2 {K : Type} [Field K] [NumberField K] {d : ℕ}
    (hd : finrank ℚ K ≤ d) {C : ℝ} (hC : 0 ≤ C) (θ : K)
    (hcoeff : ∀ k, logHeight₁ ((minpoly ℚ θ).coeff k) ≤ C * (logHeight₁ θ + 1)) :
    logHeight₁ (aeval θ (derivative (minpoly ℚ θ))) ≤
      logDef_45 d C * (logHeight₁ θ + 1) := by
  set p := minpoly ℚ θ
  set h := logHeight₁ θ
  have h0 : 0 ≤ h := zero_le_logHeight₁ θ
  have aux_sym_8921 : p.natDegree ≤ d := (minpoly.natDegree_le θ).trans hd
  have h_step_13311 : p.derivative.natDegree ≤ d := (natDegree_derivative_le p).trans (by omega)
  set s := Finset.range (p.derivative.natDegree + 1)
  have hs : s.card ≤ d + 1 := by simp only [s, Finset.card_range]; omega
  have hs1 : 1 ≤ s.card := by simp [s]
  have h_step_28299 : 0 ≤ Real.log ((d : ℝ) + 1) :=
    Real.log_nonneg (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
  have h_step_52458 : Real.log s.card ≤ Real.log ((d : ℝ) + 1) :=
    Real.log_le_log (by exact_mod_cast hs1) (by exact_mod_cast hs)
  have hdR : (finrank ℚ K : ℝ) ≤ d := by exact_mod_cast hd
  have h_step_12338 : ∀ k ∈ s, logHeight₁ (p.derivative.coeff k • θ ^ k) ≤
      (d * (C + Real.log (d + 1)) + d) * (h + 1) := by
    intro k hk
    have hk' : k ≤ d := by simp only [s, Finset.mem_range] at hk; omega
    have h_step_53081 : (k : ℝ) ≤ d := by exact_mod_cast hk'
    have hc : logHeight₁ (p.derivative.coeff k) ≤ C * (h + 1) + Real.log (d + 1) := by
      rw [coeff_derivative]
      have aux_sym_1276 : logHeight₁ ((k : ℚ) + 1) = Real.log ((k : ℝ) + 1) := by
        have := Rat.logHeight₁_natCast (k + 1)
        push_cast at this
        exact this
      calc logHeight₁ (p.coeff (k + 1) * ((k : ℚ) + 1))
          ≤ logHeight₁ (p.coeff (k + 1)) + logHeight₁ ((k : ℚ) + 1) := logHeight₁_mul_le _ _
        _ ≤ C * (h + 1) + Real.log (d + 1) := by
          rw [aux_sym_1276]
          gcongr
          exact hcoeff _
    have hc0 : 0 ≤ logHeight₁ (p.derivative.coeff k) := zero_le_logHeight₁ _
    rw [Algebra.smul_def]
    calc logHeight₁ (algebraMap ℚ K (p.derivative.coeff k) * θ ^ k)
        ≤ logHeight₁ (algebraMap ℚ K (p.derivative.coeff k)) + logHeight₁ (θ ^ k) :=
          logHeight₁_mul_le _ _
      _ = finrank ℚ K * logHeight₁ (p.derivative.coeff k) + k * h := by
          rw [finrank_alg_hom_eq_of_number_field_lem_2, logHeight₁_pow]
      _ ≤ d * (C * (h + 1) + Real.log (d + 1)) + d * h := by
          gcongr
      _ ≤ (d * (C + Real.log (d + 1)) + d) * (h + 1) := by
          have aux_sym_6653 : (0 : ℝ) ≤ d := d.cast_nonneg
          nlinarith [mul_nonneg aux_sym_6653 h_step_28299, mul_nonneg (mul_nonneg aux_sym_6653 h_step_28299) h0]
  have hsum : ∑ k ∈ s, logHeight₁ (p.derivative.coeff k • θ ^ k) ≤
      s.card * ((d * (C + Real.log (d + 1)) + d) * (h + 1)) := by
    have := Finset.sum_le_card_nsmul s _ _ h_step_12338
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
    _ ≤ logDef_45 d C * (h + 1) := by
        unfold logDef_45
        have aux_sym_6653 : (0 : ℝ) ≤ d := d.cast_nonneg
        nlinarith [mul_nonneg (mul_nonneg aux_sym_6653 h_step_28299) h0]

private lemma finrank_le_of_number_field_lem_4 {F : Type} [Field F] [NumberField F] {x : F} {Q : ℝ}
    (hx : logHeight ![(1 : F), x] / finrank ℚ F ≤ Q) : logHeight₁ x ≤ finrank ℚ F * Q := by
  have hF : (0 : ℝ) < finrank ℚ F := by exact_mod_cast Module.finrank_pos
  rw [eq_of_number_field_lem_66, div_le_iff₀ hF] at hx
  linarith

private lemma finrank_le_of_number_field_lem_3 (L L' : Type) [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] :
    finrank ℚ L ≤ finrank ℚ L' ∧ finrank L L' ≤ finrank ℚ L' := by
  have : FiniteDimensional L L' := Module.Finite.of_restrictScalars_finite ℚ L L'
  have h_step_31016 : 0 < finrank ℚ L := Module.finrank_pos
  have h_step_54435 : 0 < finrank L L' := Module.finrank_pos
  rw [← Module.finrank_mul_finrank ℚ L L']
  exact ⟨Nat.le_mul_of_pos_right _ h_step_54435, Nat.le_mul_of_pos_left _ h_step_31016⟩

private lemma finrank_le_of_number_field_lem_6 {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {d : ℕ} (hd : finrank ℚ L' ≤ d) {Q : ℝ} (hQ : 0 ≤ Q) {x : L}
    (hx : logHeight ![(1 : L), x] / finrank ℚ L ≤ Q) :
    (finrank L L' : ℝ) * logHeight₁ x ≤ d * Q := by
  have h_step_34374 : (finrank ℚ L : ℝ) * finrank L L' = finrank ℚ L' := by
    exact_mod_cast Module.finrank_mul_finrank ℚ L L'
  have hdR : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hd
  calc (finrank L L' : ℝ) * logHeight₁ x ≤ finrank L L' * (finrank ℚ L * Q) := by
        gcongr; exact finrank_le_of_number_field_lem_4 hx
    _ = finrank ℚ L' * Q := by rw [← h_step_34374]; ring
    _ ≤ d * Q := by gcongr

private lemma ne_zero_of_number_field_finrank_lem_3 {𝒞 : Cone} {L L' : Type} [Field L] [NumberField L]
    [Field L'] [NumberField L'] [Algebra L L'] {g a d : ℕ} {C Q : ℝ} (hd : finrank ℚ L' ≤ d)
    (hQ : 0 ≤ Q) (E : aux_sym_10522 𝒞 L L') {t : 𝒞.θ → L} {y : 𝒞.η → L'} (hE : E.intermediateFieldAevalSumDef g t y)
    (h_step_7003 : logHeight ![(1 : L), E.aux_sym_5344] / finrank ℚ L ≤ Q)
    (hG : logHeight ![(1 : L'), E.G] / finrank ℚ L' ≤ Q)
    (hcoeff : ∀ k, logHeight ![(1 : ℚ), (minpoly ℚ E.aux_sym_5344).coeff k] ≤
      C * (logHeight ![(1 : L), E.aux_sym_5344] + 1)) :
    E.polyAlgHomNormDef_2 g a ≠ 0 ∧ logHeight₁ (E.polyAlgHomNormDef_2 g a) ≤
      g * a * ((2 * d + 1) *
        (logDef_45 d (max C 0) * d * (Q + 1) + d * Q)) := by
  set B := logDef_45 d (max C 0)
  obtain ⟨h_step_40507, hrd⟩ := finrank_le_of_number_field_lem_3 L L'
  have hB0 : 0 ≤ B := by
    have := le_max_right C 0
    have h_step_28299 : 0 ≤ Real.log ((d : ℝ) + 1) :=
      Real.log_nonneg (by linarith [(d.cast_nonneg : (0 : ℝ) ≤ d)])
    simp only [B, logDef_45]
    positivity
  have h_step_12391 : ∀ k, logHeight₁ ((minpoly ℚ E.aux_sym_5344).coeff k) ≤
      max C 0 * (logHeight₁ E.aux_sym_5344 + 1) := by
    intro k
    have h1 := hcoeff k
    rw [eq_of_number_field_lem_66, eq_of_number_field_lem_66] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (by linarith [zero_le_logHeight₁ E.aux_sym_5344]))
  have hc := aeval_le_of_coeff_lem_2 (h_step_40507.trans hd) (le_max_right _ _) E.aux_sym_5344 h_step_12391
  set c := aeval E.aux_sym_5344 (derivative (minpoly ℚ E.aux_sym_5344)) with h_step_47321
  have hc0 : c ≠ 0 := (Algebra.IsSeparable.isSeparable ℚ E.aux_sym_5344).aeval_derivative_ne_zero
    (minpoly.aeval ℚ E.aux_sym_5344)
  have h_step_1915 : algebraMap L L' c * E.G ≠ 0 :=
    mul_ne_zero ((_root_.map_ne_zero _).mpr hc0) hE.2.2.2.1
  refine ⟨pow_ne_zero _ (Algebra.norm_ne_zero_iff.mpr h_step_1915), ?_⟩
  unfold aux_sym_10522.polyAlgHomNormDef_2
  rw [← h_step_47321, logHeight₁_pow]
  have hnorm := finrank_norm_le_of_number_field_lem_6 (algebraMap L L' c * E.G)
  have hmul := logHeight₁_mul_le (algebraMap L L' c) E.G
  rw [finrank_alg_hom_eq_of_number_field_lem_2] at hmul
  have h_step_34374 : (finrank ℚ L : ℝ) * finrank L L' = finrank ℚ L' := by
    exact_mod_cast Module.finrank_mul_finrank ℚ L L'
  have hdR : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hd
  have h_step_2997 : (finrank L L' : ℝ) ≤ d := by exact_mod_cast hrd.trans hd
  have h_step_14893 := finrank_le_of_number_field_lem_4 h_step_7003
  have hrc : (finrank L L' : ℝ) * logHeight₁ c ≤ B * d * (Q + 1) := by
    calc (finrank L L' : ℝ) * logHeight₁ c
        ≤ finrank L L' * (B * (finrank ℚ L * Q + 1)) := by
          gcongr
          exact hc.trans (by gcongr)
      _ = B * (finrank ℚ L' * Q + finrank L L') := by rw [← h_step_34374]; ring
      _ ≤ B * (d * Q + d) := by gcongr
      _ = B * d * (Q + 1) := by ring
  have h_step_43943 : logHeight₁ E.G ≤ d * Q := (finrank_le_of_number_field_lem_4 hG).trans (by gcongr)
  have hinner : logHeight₁ (algebraMap L L' c * E.G) ≤ B * d * (Q + 1) + d * Q := by linarith
  have h_step_42136 : logHeight₁ (Algebra.norm ℚ (algebraMap L L' c * E.G)) ≤
      (2 * d + 1) * (B * d * (Q + 1) + d * Q) :=
    hnorm.trans (mul_le_mul (by linarith) hinner (zero_le_logHeight₁ _) (by positivity))
  push_cast
  exact mul_le_mul_of_nonneg_left h_step_42136 (by positivity)

private lemma alg_hom_norm_ne_zero_of_number_field_lem {L L' : Type} [Field L] [NumberField L] [Field L']
    [NumberField L'] [Algebra L L'] {d : ℕ} (hd : finrank ℚ L' ≤ d) {Q : ℝ} (hQ : 0 ≤ Q) {x : L}
    (hx0 : x ≠ 0) (hx : logHeight ![(1 : L), x] / finrank ℚ L ≤ Q) :
    Algebra.norm ℚ (algebraMap L L' x) ≠ 0 ∧
      logHeight₁ (Algebra.norm ℚ (algebraMap L L' x)) ≤ (2 * d + 1) * (d * Q) := by
  refine ⟨Algebra.norm_ne_zero_iff.mpr ((_root_.map_ne_zero _).mpr hx0), ?_⟩
  have h1 := finrank_norm_le_of_number_field_lem_6 (algebraMap L L' x)
  rw [finrank_alg_hom_eq_of_number_field_lem_2] at h1
  have h3 := finrank_le_of_number_field_lem_6 hd hQ hx
  have hdR : (finrank ℚ L' : ℝ) ≤ d := by exact_mod_cast hd
  exact h1.trans (mul_le_mul (by linarith) h3 (by positivity) (by positivity))

private lemma aux_le_lem_10516 {w : ℤ} {a e g k : ℕ} (hw : w = a * ((e : ℤ) - g * k) + 1) :
    (((-w).toNat : ℕ) : ℝ) ≤ a * (e + g * k) + 1 ∧ ((w.toNat : ℕ) : ℝ) ≤ a * (e + g * k) + 1 := by
  have h1 : (0 : ℤ) ≤ a * (g * k) := by positivity
  have h2 : (0 : ℤ) ≤ a * e := by positivity
  have hu : (((-w).toNat : ℕ) : ℤ) ≤ a * (e + g * k) + 1 := by
    rw [Int.toNat_eq_max]
    exact max_le (by rw [hw]; nlinarith) (by positivity)
  have aux_sym_6589 : ((w.toNat : ℕ) : ℤ) ≤ a * (e + g * k) + 1 := by
    rw [Int.toNat_eq_max]
    exact max_le (by rw [hw]; nlinarith) (by positivity)
  exact ⟨by exact_mod_cast hu, by exact_mod_cast aux_sym_6589⟩

private lemma aux_le_lem_5958 {a a' g e k d B Q T aux_sym_1288 u v : ℝ} (ha : 0 ≤ a) (ha' : 0 ≤ a')
    (hg : 0 ≤ g) (he : 0 ≤ e) (hk : 0 ≤ k) (hQ : 0 ≤ Q)
    (aux_sym_4786 : 0 ≤ T) (hT : T ≤ (2 * d + 1) * (B * d + d) * (Q + 1)) (h_step_45009 : 0 ≤ aux_sym_1288)
    (h_step_47151 : aux_sym_1288 ≤ (2 * d + 1) * d * (Q + 1)) (hu : u ≤ a * (e + g * k) + 1)
    (aux_sym_6589 : v ≤ a * (e + g * k) + 1) :
    (a' * Q + g * a * T + u * aux_sym_1288) + (a' * Q + g * a * T + v * aux_sym_1288) ≤
      (2 + 2 * g * ((2 * d + 1) * (B * d + d)) + 2 * ((e + g * k + 1) * ((2 * d + 1) * d))) *
        ((a + a' + 1) * (Q + 1)) := by
  set S := a + a' + 1 with hS
  have hS0 : 0 ≤ S := by positivity
  have aux_sym_799 : a' * Q ≤ S * (Q + 1) :=
    mul_le_mul (by linarith) (by linarith) hQ hS0
  have aux_sym_4050 : g * a * T ≤ g * ((2 * d + 1) * (B * d + d)) * (S * (Q + 1)) := by
    calc g * a * T ≤ g * S * ((2 * d + 1) * (B * d + d) * (Q + 1)) := by
          gcongr; linarith
      _ = _ := by ring
  have hW : a * (e + g * k) + 1 ≤ (e + g * k + 1) * S := by
    rw [hS]; nlinarith [mul_nonneg ha' (add_nonneg he (mul_nonneg hg hk))]
  have hu' : u ≤ (e + g * k + 1) * S := hu.trans hW
  have hv' : v ≤ (e + g * k + 1) * S := aux_sym_6589.trans hW
  have hu0 : u * aux_sym_1288 ≤ (e + g * k + 1) * S * ((2 * d + 1) * d * (Q + 1)) :=
    mul_le_mul hu' h_step_47151 h_step_45009 (by positivity)
  have aux_sym_10642 : v * aux_sym_1288 ≤ (e + g * k + 1) * S * ((2 * d + 1) * d * (Q + 1)) :=
    mul_le_mul hv' h_step_47151 h_step_45009 (by positivity)
  have : (2 + 2 * g * ((2 * d + 1) * (B * d + d)) + 2 * ((e + g * k + 1) * ((2 * d + 1) * d))) *
      (S * (Q + 1)) = 2 * (S * (Q + 1)) + 2 * (g * ((2 * d + 1) * (B * d + d)) * (S * (Q + 1))) +
      2 * ((e + g * k + 1) * S * ((2 * d + 1) * d * (Q + 1))) := by ring
  rw [this]
  linarith


private lemma ne_zero_of_intermediate_field_number_field_lem_2 {𝒞 : Cone} {g e d : ℕ} {K C₀ AuxStruct245 : ℝ} {a₀ : 𝒞.θ} {α : 𝒞.A}
    (h_step_41877 : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d → ∀ θ : L,
      IntermediateField.adjoin ℚ {θ} = ⊤ →
      ∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤ AuxStruct245 * (logHeight ![(1 : L), θ] + 1))
    (a a' : ℕ) {L L' : Type} [Field L] [NumberField L] [Field L'] [NumberField L'] [Algebra L L']
    {t : 𝒞.θ → L} {y : 𝒞.η → L'} {D aux_sym_6401 : aux_sym_10522 𝒞 L L'} {n aux_sym_3125 : ℤ}
    (h_step_52168 : 𝒞.intermediateFieldNumberFieldFinrankDef_53 d K a₀ α t y) (hV : D.intermediateFieldAevalSumDef g t y) (h_step_20369 : aux_sym_6401.intermediateFieldAevalSumDef g t y)
    (h_step_7003 : logHeight ![(1 : L), D.aux_sym_5344] / finrank ℚ L ≤ C₀ * (numberFieldFinrankDef_40 t + 1))
    (h_step_3153 : logHeight ![(1 : L), aux_sym_6401.aux_sym_5344] / finrank ℚ L ≤ C₀ * (numberFieldFinrankDef_40 t + 1))
    (hG : logHeight ![(1 : L'), D.G] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1))
    (h_step_39906 : logHeight ![(1 : L'), aux_sym_6401.G] / finrank ℚ L' ≤ C₀ * (numberFieldFinrankDef_40 t + 1))
    (aux_sym_6910 : logHeight ![(1 : L), aux_sym_6401.s / D.s] / finrank ℚ L ≤ C₀ * (numberFieldFinrankDef_40 t + 1))
    (hn : 0 < n) (hnS : 0 < aux_sym_3125) (h_step_31351 : Real.log n ≤ C₀ * (numberFieldFinrankDef_40 t + 1))
    (h_step_48371 : Real.log aux_sym_3125 ≤ C₀ * (numberFieldFinrankDef_40 t + 1)) :
    algHomNormDef D aux_sym_6401 n aux_sym_3125 g e a a' ≠ 0 ∧
      logHeight₁ (algHomNormDef D aux_sym_6401 n aux_sym_3125 g e a a') ≤
        (2 + 2 * g * ((2 * d + 1) * (logDef_45 d (max AuxStruct245 0) * d + d)) +
          2 * ((e + g * 𝒞.k₁ + 1) * ((2 * d + 1) * d))) * (max C₀ 0 + 1) * (a + a' + 1) *
          (numberFieldFinrankDef_40 t + 1) := by
  have hd : finrank ℚ L' ≤ d := h_step_52168.1
  have h_step_40507 : finrank ℚ L ≤ d := (finrank_le_of_number_field_lem_3 L L').1.trans hd
  have aux_sym_6653 : (0 : ℝ) ≤ d := d.cast_nonneg
  have aux_sym_5952 : 0 ≤ numberFieldFinrankDef_40 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have h_step_49236 : (0 : ℝ) < finrank ℚ L := by exact_mod_cast Module.finrank_pos
  have h_step_17208 : 0 ≤ C₀ * (numberFieldFinrankDef_40 t + 1) := le_trans (div_nonneg (logHeight_nonneg _) h_step_49236.le) h_step_7003
  obtain ⟨hP0, h_step_35345⟩ := ne_zero_of_number_field_finrank_lem_3 (a := a) hd h_step_17208 D hV h_step_7003 hG
    (h_step_41877 L h_step_40507 D.aux_sym_5344 hV.2.1)
  obtain ⟨h_step_32682, h_step_7515⟩ := ne_zero_of_number_field_finrank_lem_3 (a := a) hd h_step_17208 aux_sym_6401 h_step_20369 h_step_3153 h_step_39906
    (h_step_41877 L h_step_40507 aux_sym_6401.aux_sym_5344 h_step_20369.2.1)
  obtain ⟨h_step_24673, hΛ⟩ := alg_hom_norm_ne_zero_of_number_field_lem (L' := L') hd h_step_17208
    (div_ne_zero h_step_20369.2.2.1 hV.2.2.1) aux_sym_6910
  obtain ⟨hu, aux_sym_6589⟩ := aux_le_lem_10516 (w := auxDef_7992 (𝒞 := 𝒞) g e a) (k := 𝒞.k₁) rfl
  have h_step_56121 : logHeight₁ (n : ℚ) ≤ C₀ * (numberFieldFinrankDef_40 t + 1) := by
    rw [aux_eq_lem_5634 hn.ne', abs_of_pos (by exact_mod_cast hn)]; exact h_step_31351
  have h_step_10535 : logHeight₁ (aux_sym_3125 : ℚ) ≤ C₀ * (numberFieldFinrankDef_40 t + 1) := by
    rw [aux_eq_lem_5634 hnS.ne', abs_of_pos (by exact_mod_cast hnS)]; exact h_step_48371
  generalize hB : logDef_45 d (max AuxStruct245 0) = B at h_step_35345 h_step_7515 ⊢
  have hB0 : 0 ≤ B := by
    rw [← hB]
    have := le_max_right AuxStruct245 0
    have h_step_28299 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith)
    unfold logDef_45
    positivity
  generalize hQ : C₀ * (numberFieldFinrankDef_40 t + 1) = Q at h_step_17208 h_step_35345 h_step_7515 hΛ h_step_56121 h_step_10535
  generalize h_step_11683 : Algebra.norm ℚ (algebraMap L L' (aux_sym_6401.s / D.s)) = Λ at h_step_24673 hΛ
  have h_step_47152 : algHomNormDef D aux_sym_6401 n aux_sym_3125 g e a a' =
      (n : ℚ) ^ a' * D.polyAlgHomNormDef_2 g a * Λ ^ (-(auxDef_7992 (𝒞 := 𝒞) g e a)).toNat /
        ((aux_sym_3125 : ℚ) ^ a' * aux_sym_6401.polyAlgHomNormDef_2 g a * Λ ^ (auxDef_7992 (𝒞 := 𝒞) g e a).toNat) := by
    rw [← h_step_11683]; rfl
  generalize D.polyAlgHomNormDef_2 g a = P at hP0 h_step_35345 h_step_47152
  generalize aux_sym_6401.polyAlgHomNormDef_2 g a = aux_sym_4958 at h_step_32682 h_step_7515 h_step_47152
  generalize (-(auxDef_7992 (𝒞 := 𝒞) g e a)).toNat = u at hu h_step_47152
  generalize (auxDef_7992 (𝒞 := 𝒞) g e a).toNat = v at aux_sym_6589 h_step_47152
  rw [h_step_47152]
  have aux_sym_1930 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have h_step_27178 : (aux_sym_3125 : ℚ) ≠ 0 := by exact_mod_cast hnS.ne'
  refine ⟨div_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero _ aux_sym_1930) hP0) (pow_ne_zero _ h_step_24673))
      (mul_ne_zero (mul_ne_zero (pow_ne_zero _ h_step_27178) h_step_32682) (pow_ne_zero _ h_step_24673)), ?_⟩
  set T : ℝ := (2 * d + 1) * (B * d * (Q + 1) + d * Q) with hT
  set aux_sym_1288 : ℝ := (2 * d + 1) * (d * Q) with h_step_47151
  have aux_sym_11019 : ∀ (m : ℤ) (R : ℚ) (j : ℕ), logHeight₁ (m : ℚ) ≤ Q → logHeight₁ R ≤ g * a * T →
      logHeight₁ ((m : ℚ) ^ a' * R * Λ ^ j) ≤ a' * Q + g * a * T + j * aux_sym_1288 := by
    intro m R j hm hR
    calc logHeight₁ ((m : ℚ) ^ a' * R * Λ ^ j)
        ≤ logHeight₁ ((m : ℚ) ^ a' * R) + logHeight₁ (Λ ^ j) := logHeight₁_mul_le _ _
      _ ≤ logHeight₁ ((m : ℚ) ^ a') + logHeight₁ R + logHeight₁ (Λ ^ j) := by
          gcongr; exact logHeight₁_mul_le _ _
      _ = a' * logHeight₁ (m : ℚ) + logHeight₁ R + j * logHeight₁ Λ := by
          rw [logHeight₁_pow, logHeight₁_pow]
      _ ≤ a' * Q + g * a * T + j * aux_sym_1288 := by gcongr
  have hnum := aux_sym_11019 n P u h_step_56121 h_step_35345
  have hden := aux_sym_11019 aux_sym_3125 aux_sym_4958 v h_step_10535 h_step_7515
  have aux_sym_4786 : 0 ≤ T := by positivity
  have h_step_44532 : T ≤ (2 * d + 1) * (B * d + d) * (Q + 1) := by
    have h1 : (d : ℝ) * Q ≤ d * (Q + 1) := mul_le_mul_of_nonneg_left (by linarith) aux_sym_6653
    have : B * d * (Q + 1) + d * Q ≤ (B * d + d) * (Q + 1) := by
      calc B * d * (Q + 1) + d * Q ≤ B * d * (Q + 1) + d * (Q + 1) := by linarith only [h1]
        _ = _ := by ring
    calc T ≤ (2 * d + 1) * ((B * d + d) * (Q + 1)) := by rw [hT]; gcongr
      _ = _ := by ring
  have h_step_5381 : aux_sym_1288 ≤ (2 * d + 1) * d * (Q + 1) := by
    calc aux_sym_1288 ≤ (2 * d + 1) * (d * (Q + 1)) := by rw [h_step_47151]; gcongr; linarith
      _ = _ := by ring
  have h_step_21562 := aux_le_lem_5958 (a := a) (a' := a') (g := g) (e := e) (k := 𝒞.k₁) (d := d)
    (u := u) (v := v) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) h_step_17208 aux_sym_4786 h_step_44532 (by positivity) h_step_5381 hu aux_sym_6589
  have h_step_8187 : Q + 1 ≤ (max C₀ 0 + 1) * (numberFieldFinrankDef_40 t + 1) := by
    have : C₀ * (numberFieldFinrankDef_40 t + 1) ≤ max C₀ 0 * (numberFieldFinrankDef_40 t + 1) :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (by linarith)
    have hM1 : 1 ≤ numberFieldFinrankDef_40 t + 1 := by linarith
    rw [← hQ]
    linarith only [this, hM1]
  have h_step_18868 : 0 ≤ 2 + 2 * (g : ℝ) * ((2 * d + 1) * (B * d + d)) +
      2 * ((e + g * 𝒞.k₁ + 1) * ((2 * d + 1) * d)) := by positivity
  rw [div_eq_mul_inv]
  calc _ ≤ logHeight₁ ((n : ℚ) ^ a' * P * Λ ^ u) +
        logHeight₁ (((aux_sym_3125 : ℚ) ^ a' * aux_sym_4958 * Λ ^ v)⁻¹) := logHeight₁_mul_le _ _
    _ = logHeight₁ ((n : ℚ) ^ a' * P * Λ ^ u) + logHeight₁ ((aux_sym_3125 : ℚ) ^ a' * aux_sym_4958 * Λ ^ v) := by
        rw [logHeight₁_inv]
    _ ≤ (a' * Q + g * a * T + u * aux_sym_1288) + (a' * Q + g * a * T + v * aux_sym_1288) := add_le_add hnum hden
    _ ≤ _ := h_step_21562
    _ ≤ _ := by
        have h2 : ((a : ℝ) + a' + 1) * (Q + 1) ≤
            (a + a' + 1) * ((max C₀ 0 + 1) * (numberFieldFinrankDef_40 t + 1)) :=
          mul_le_mul_of_nonneg_left h_step_8187 (by positivity)
        calc _ ≤ _ * ((a + a' + 1) * ((max C₀ 0 + 1) * (numberFieldFinrankDef_40 t + 1))) :=
              mul_le_mul_of_nonneg_left h2 h_step_18868
          _ = _ := by ring

private def auxDef_4099 (x : ℕ × ℕ) : ℕ :=
  (2 + 2 * x.1 * ((2 * x.1 + 1) *
    (((x.1 + 1) * (x.1 * (x.2 + x.1) + x.1) + x.1 * x.1) * x.1 + x.1)) +
    2 * ((x.1 + x.1 * x.1 + 1) * ((2 * x.1 + 1) * x.1))) * (x.1 + 1)

private lemma computable_lem_615 : Primrec auxDef_4099 := by
  unfold auxDef_4099
  repeat' first
    | exact Primrec.fst
    | exact Primrec.snd
    | exact Primrec.const _
    | refine Primrec.nat_add.comp ?_ ?_
    | refine Primrec.nat_mul.comp ?_ ?_

private lemma log_le_lem_747 (d : ℕ) : Real.log ((d : ℝ) + 1) ≤ d := by
  have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < d + 1)
  linarith

private lemma aux_le_lem_10026 {g e d k C₀ N c : ℕ} (hg : g ≤ N) (he : e ≤ N)
    (hd : d ≤ N) (hk : k ≤ N) (hC₀ : C₀ ≤ N) :
    (2 + 2 * (g : ℝ) * ((2 * d + 1) * (logDef_45 d (max (c : ℝ) 0) * d + d)) +
        2 * ((e + g * k + 1) * ((2 * d + 1) * d))) * (max (C₀ : ℝ) 0 + 1) ≤
      (auxDef_4099 (N, c) : ℝ) := by
  have h_step_52882 : (g : ℝ) ≤ N := by exact_mod_cast hg
  have heR : (e : ℝ) ≤ N := by exact_mod_cast he
  have hdR : (d : ℝ) ≤ N := by exact_mod_cast hd
  have h_step_53081 : (k : ℝ) ≤ N := by exact_mod_cast hk
  have h_step_20758 : (C₀ : ℝ) ≤ N := by exact_mod_cast hC₀
  have h_step_46413 : 0 ≤ Real.log ((d : ℝ) + 1) := Real.log_nonneg (by linarith [d.cast_nonneg (α := ℝ)])
  have aux_sym_5417 : Real.log ((d : ℝ) + 1) ≤ N := (log_le_lem_747 d).trans hdR
  have hB : logDef_45 d (max (c : ℝ) 0) ≤
      ((N : ℝ) + 1) * (N * (c + N) + N) + N * N := by
    rw [max_eq_left (Nat.cast_nonneg c)]
    unfold logDef_45
    gcongr
  have hB0 : 0 ≤ logDef_45 d (max (c : ℝ) 0) := by
    rw [max_eq_left (Nat.cast_nonneg c)]
    unfold logDef_45
    positivity
  rw [max_eq_left (Nat.cast_nonneg C₀)]
  unfold auxDef_4099
  push_cast
  gcongr

theorem aux_lem_11705 : auxDef_9376 := by
  rintro ⟨F, hFc, hF⟩
  refine ⟨fun N => auxDef_4099 (N, F N),
    computable_lem_615.to_comp.comp (Computable.id.pair hFc), ?_⟩
  intro 𝒞 N g e d K C₀ a₀ α hsize hg he hd hK hC₀ a a' L L' _ _ _ _ _ t y D aux_sym_6401 n aux_sym_3125 h_step_52168 hV h_step_20369
    h_step_7003 h_step_3153 hG h_step_39906 aux_sym_6910 hn hnS h_step_31351 h_step_48371
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hk, -⟩ := hsize
  have h_step_41877 : ∀ (L : Type) [Field L] [NumberField L], finrank ℚ L ≤ d → ∀ θ : L,
      IntermediateField.adjoin ℚ {θ} = ⊤ → ∀ k, logHeight ![(1 : ℚ), (minpoly ℚ θ).coeff k] ≤
        (F N : ℝ) * (logHeight ![(1 : L), θ] + 1) := by
    intro L _ _ h_step_40507 θ hθ
    exact (hF N d hd L h_step_40507 θ hθ).1
  obtain ⟨h0, hle⟩ := ne_zero_of_intermediate_field_number_field_lem_2 (e := e) h_step_41877 a a' h_step_52168 hV h_step_20369 h_step_7003 h_step_3153 hG h_step_39906 aux_sym_6910 hn hnS
    h_step_31351 h_step_48371
  refine ⟨h0, hle.trans ?_⟩
  have aux_sym_5952 : 0 ≤ numberFieldFinrankDef_40 t := div_nonneg (logHeight_nonneg _) (Nat.cast_nonneg _)
  have hκ := aux_le_lem_10026 (c := F N) hg he hd hk hC₀
  have ha : (0 : ℝ) ≤ a + a' + 1 := by positivity
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hκ ha) (by linarith)

end aux_sym_5167.aux_sym_6953
