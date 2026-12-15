module
public import Proofs.WittSubspace.WittSubspaceNs82WittSubspace336
public import Proofs.PolynomialRings.WittSubspaceNs70PolyPolynomialRingsPoly

@[expose] public section

open scoped BigOperators
noncomputable section
namespace Arithmetic2.WittSubspaceNs82
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs1650.WittSubspaceNs1048 MvPolynomial NumberField Arithmetic2.WittSubspaceNs70

private theorem polynomial_rings_le_lem_188 {r q : ℕ} (hr : 1 ≤ r) {h o A J : ℝ} {ℓ : CoreArithmeticNs2806 r → ℝ} (ho : 0 ≤ o)
    (h_le_hyp_10100 : o ≤ h) (hA : 0 ≤ A) (h_le_hyp_10526 : A ≤ q * h + o) (matrix_eq_zero_lem_168 : 10 * (q + 2) * h ≤ J) (h_lt_hyp_1466 : 0 < J)
    (hℓ : ∀ x, 0 ≤ ℓ x) (core_arithmetic_eq_lem_7230 : ∀ x, 5 * ℓ x ≤ J) (ha : ℓ CoreArithmeticNs2806.coreArithmeticDef_472 ≤ h + o) (hb : ℓ CoreArithmeticNs2806.mvpolyPolyDerivDef ≤ h + o)
    (hβ : ℓ CoreArithmeticNs2806.beta ≤ (q * h - A + o) / r) (hc : ℓ CoreArithmeticNs2806.matrix_linear_prop_of_matrix_lem ≤ A + o) (x : CoreArithmeticNs2806 r) :
    ℓ x ≤ wittSubspaceDef_794 q r h o A J (fun y => ℓ y / J) x * J ∧ wittSubspaceDef_794 q r h o A J (fun y => ℓ y / J) x ≤ 1 / 5 ∧
      0 ≤ wittSubspaceDef_794 q r h o A J (fun y => ℓ y / J) x := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hq : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hh : 0 ≤ h := ho.trans h_le_hyp_10100
  have h_le_hyp_5456 : 0 ≤ q * h := mul_nonneg hq hh
  unfold wittSubspaceDef_794
  split_ifs with h1 h2 h3
  · refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']
      rcases h1 with rfl | rfl <;> assumption
    · rw [div_le_iff₀ h_lt_hyp_1466]
      linarith
  · subst h2
    refine ⟨?_, ?_, div_nonneg (by linarith) (by positivity)⟩
    · have e : (q * h - A + o) / (r * J) * J = (q * h - A + o) / r := by field_simp
      rw [e]
      exact hβ
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.2 hr') h_lt_hyp_1466.le]
  · subst h3
    refine ⟨?_, ?_, by positivity⟩
    · rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne']
      exact hc
    · rw [div_le_iff₀ h_lt_hyp_1466]
      linarith
  · refine ⟨by rw [div_mul_cancel₀ _ h_lt_hyp_1466.ne'], ?_, div_nonneg (hℓ x) h_lt_hyp_1466.le⟩
    rw [div_le_iff₀ h_lt_hyp_1466]
    linarith [core_arithmetic_eq_lem_7230 x]

theorem polynomial_rings_eq_lem_6272 : IsWittSubspaceEqPred322 := by
  intro h_eq_hyp_9156 h_step_hyp_29920 h_mem_hyp_232 h_step_hyp_34740 h_step_hyp_58062 h_step_hyp_24034 h_step_hyp_51340 h_le_hyp_9524 cF hF hA hR s m κ d q t J₀ Q hd hq hc hO F _ _ h_diff_hyp_104 G hG hsq B hB a b
    hb hy h_ne_zero_hyp_1368
  by_contra hcon
  obtain ⟨hgk, -, h_step_hyp_51584, -, -, IsPolyCoeffNatDegLePred6, norm_le_lem_480, hl, -⟩ := h_mem_hyp_232 s m κ d q t hd hq
  have hB0 : 0 ≤ B := (log_height_ne_zero_lem_4 _).trans (hB 0)
  have hL := discr_abs_le_lem_18 F
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hq' : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hk' : (5 : ℝ) ≤ matrixLinearDef_290 s m κ d q t := by exact_mod_cast h_step_hyp_51584
  have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
  obtain ⟨o, ho⟩ : ∃ o : ℝ, o = cF d q (wittSubspaceDef_336 q t) * (discrLogAbsDef_6 F + B) := ⟨_, rfl⟩
  have h_le_hyp_1724 : 0 ≤ o := by rw [ho]; positivity
  have hK0 : (0 : ℝ) ≤ wittSubspaceDef_772 q s (wittSubspaceDef_312 s q t) m * o := mul_nonneg (Nat.cast_nonneg _) h_le_hyp_1724
  have h_ne_zero_hyp_604 : (0 : ℝ) ≤ Q * o := mul_nonneg (Nat.cast_nonneg _) h_le_hyp_1724
  have core_arithmetic_exists_lem_828 : (0 : ℝ) ≤ d * o := mul_nonneg (by linarith) h_le_hyp_1724
  have h_step_hyp_7972 : (3 * wittSubspaceDef_772 q s (wittSubspaceDef_312 s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o + J₀ + Q + 1 ≤
      AbcStatement.ht ((a : F) / b) := by
    have e : (artinGaloisDef_10 cF s m d q t J₀ Q : ℝ) * (discrLogAbsDef_6 F + B) =
        (3 * wittSubspaceDef_772 q s (wittSubspaceDef_312 s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o + (J₀ + Q + 1) * (discrLogAbsDef_6 F + B) := by
      rw [ho, artinGaloisDef_10]
      push_cast
      ring
    have := le_mul_of_one_le_right (by positivity : (0 : ℝ) ≤ J₀ + Q + 1) (by linarith : 1 ≤ discrLogAbsDef_6 F + B)
    linarith
  have h_eq_hyp_9128 : (Q : ℝ) * discrLogAbsDef_6 F ≤ AbcStatement.ht ((a : F) / b) := by
    have e : (artinGaloisDef_10 cF s m d q t J₀ Q : ℝ) * (discrLogAbsDef_6 F + B) =
        (3 * wittSubspaceDef_772 q s (wittSubspaceDef_312 s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o + (J₀ + Q + 1) * (discrLogAbsDef_6 F + B) := by
      rw [ho, artinGaloisDef_10]
      push_cast
      ring
    have h1 : (Q : ℝ) * discrLogAbsDef_6 F ≤ Q * (discrLogAbsDef_6 F + B) := mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg Q)
    have h2 : (0 : ℝ) ≤ (J₀ + 1) * (discrLogAbsDef_6 F + B) := mul_nonneg (by positivity) (by linarith)
    have h3 : (0 : ℝ) ≤ (3 * wittSubspaceDef_772 q s (wittSubspaceDef_312 s q t) m + 8 * d + 2 * Q + 1 : ℝ) * o :=
      mul_nonneg (by positivity) h_le_hyp_1724
    linarith
  obtain ⟨h, G', s₀, n₀, M, Δ, A, z, hh, fd⟩ := hF F d q (wittSubspaceDef_336 q t) (wittSubspaceDef_242 q m) h_diff_hyp_104 hq norm_le_lem_480 G hG hsq B hB0
    hB a b hb hy (by rw [← ho]; linarith)
  rw [← ho] at fd
  have h_le_hyp_10100 := fd.small.2
  have h_step_hyp_26740 : 1 ≤ h := by linarith
  have h_le_hyp_11388 : (3 * wittSubspaceDef_772 q s (wittSubspaceDef_312 s q t) m + 8 * d : ℝ) * o ≤ h := by linarith
  have h_dvd_hyp_98 : 8 * d * o ≤ h := by linarith
  have h_le_hyp_1082 : Q * (2 * o) ≤ h := by linarith
  have hN : IsPrimeSpectrumIdealNormIdealLtPred10 q G a b ≤ ((q : ℝ) - 2 - 1 / (t + 1)) * h := by
    have hδ : 1 / ((t : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith
    have := mul_le_mul_of_nonneg_left hh (by linarith : (0 : ℝ) ≤ q - 2 - 1 / (t + 1))
    linarith [not_le.1 hcon]
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = 2 * (wittSubspaceDef_242 q m : ℝ) + 9 * d * q := ⟨_, rfl⟩
  have h_step_hyp_48280 : wittSubspaceDef_702 d q m h = 10 * d * P * h := by rw [hP, wittSubspaceDef_702]
  have infPlaceFinPlaceDiscrDef : (0 : ℝ) ≤ h := by linarith
  have hP1 : q + 2 ≤ P := by
    have : (0 : ℝ) ≤ wittSubspaceDef_242 q m := Nat.cast_nonneg _
    have : (q : ℝ) ≤ d * q := le_mul_of_one_le_left (by linarith) hd'
    rw [hP]
    linarith
  have h_step_hyp_40060 : 0 ≤ P * h := mul_nonneg (by linarith) infPlaceFinPlaceDiscrDef
  have hdP : 10 * P * h ≤ wittSubspaceDef_702 d q m h := by
    rw [h_step_hyp_48280]
    linarith [mul_nonneg (sub_nonneg.2 hd') h_step_hyp_40060]
  have h_step_hyp_60666 : 6 * d * h ≤ wittSubspaceDef_702 d q m h := by
    rw [h_step_hyp_48280]
    have : (0 : ℝ) ≤ d * h := mul_nonneg (by linarith) infPlaceFinPlaceDiscrDef
    linarith [mul_nonneg this (by linarith : (0 : ℝ) ≤ P - 1)]
  have h_lt_hyp_1466 : 0 < wittSubspaceDef_702 d q m h := by
    have : (0 : ℝ) < d * h := mul_pos (by linarith) (by linarith)
    linarith
  have core_arithmetic_eq_lem_7230 : ∀ x, logHeightFinrankDef_2 (z x) ≤ P * h := fun x => by rw [hP]; exact fd.all x
  have norm_le_lem_1184 : ∀ x, artinGaloisDef (Algebra.norm ℤ (z x)) ≤ d * logHeightFinrankDef_2 (z x) := fun x => by
    have := finrank_le_lem_26 (z x)
    rwa [h_diff_hyp_104] at this
  have h_le_hyp_12064 : 10 * ((q : ℝ) + 2) * h ≤ wittSubspaceDef_702 d q m h := by
    linarith [mul_le_mul_of_nonneg_right hP1 infPlaceFinPlaceDiscrDef]
  have hwt := polynomial_rings_le_lem_188 (q := q) (J := wittSubspaceDef_702 d q m h) (ℓ := fun x => logHeightFinrankDef_2 (z x)) (by omega) h_le_hyp_1724 h_le_hyp_10100
    fd.mean.1 fd.mean.2 h_le_hyp_12064 h_lt_hyp_1466 (fun x => log_height_ne_zero_lem_4 _) (fun x => by linarith [core_arithmetic_eq_lem_7230 x])
    fd.point.1 fd.point.2 fd.beta fd.core
  have h_diff_hyp_62 : h ≤ d * h := le_mul_of_one_le_left infPlaceFinPlaceDiscrDef hd'
  beta_reduce at hwt
  obtain ⟨τ, hτ⟩ : ∃ τ : CoreArithmeticNs2806 (wittSubspaceDef_336 q t) → ℝ, τ = wittSubspaceDef_794 q (wittSubspaceDef_336 q t) h o A (wittSubspaceDef_702 d q m h)
      (fun y => logHeightFinrankDef_2 (z y) / wittSubspaceDef_702 d q m h) := ⟨_, rfl⟩
  rw [← hτ] at hwt
  have h_log_hyp_144 : ∀ x, Real.log (max 1 (house ((z x : 𝓞 F) : F))) ≤ τ x * wittSubspaceDef_702 d q m h ∧ τ x ≤ 1 / 5 :=
    fun x => ⟨(hwt x).1, (hwt x).2.1⟩
  have h_step_hyp_46040 : ∀ x, artinGaloisDef (Algebra.norm ℤ (z x)) ≤ wittSubspaceDef_702 d q m h / 5 := fun x => by
    have h1 := mul_le_mul_of_nonneg_left (core_arithmetic_eq_lem_7230 x) (by linarith : (0 : ℝ) ≤ d)
    have h2 := norm_le_lem_1184 x
    have h3 : (0 : ℝ) ≤ d * (P * h) := mul_nonneg (by linarith) h_step_hyp_40060
    rw [h_step_hyp_48280]
    linarith
  have hrel : ∀ i, (mvpolyPolyAbsDef_2 (𝓞 F) (wittSubspaceDef_336 q t) (wittSubspaceDef_242 q m) G' s₀ n₀ M i).totalDegree ≤
        matrixLinearDef_290 s m κ d q t ∧
      (∀ c, (Q : ℝ) * Real.log (max 1 (house
        ((((mvpolyPolyAbsDef_2 (𝓞 F) (wittSubspaceDef_336 q t) (wittSubspaceDef_242 q m) G' s₀ n₀ M i).coeff c : 𝓞 F) : F)))) ≤
          wittSubspaceDef_702 d q m h) ∧
      eval z (mvpolyPolyAbsDef_2 (𝓞 F) (wittSubspaceDef_336 q t) (wittSubspaceDef_242 q m) G' s₀ n₀ M i) = 0 := fun i =>
    ⟨(h_step_hyp_34740 (𝓞 F) q (wittSubspaceDef_336 q t) (wittSubspaceDef_242 q m) G' s₀ n₀ M norm_le_lem_480 fd.IsMvpolyPolySuppLePred16 i).trans IsPolyCoeffNatDegLePred6, fun c => by
      have h1 := h_step_hyp_58062 F (wittSubspaceDef_336 q t) (wittSubspaceDef_242 q m) G' s₀ n₀ M o norm_le_lem_480 h_le_hyp_1724 fd.coeff fd.const.1 fd.const.2.1
        fd.const.2.2.1 i c
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg Q : (0 : ℝ) ≤ Q)
      change (Q : ℝ) * logHeightFinrankDef_2 _ ≤ _
      linarith, fd.rel i⟩
  have hst : ∀ j < d + 1, absDef_218 d q s (wittSubspaceDef_312 s q t) m κ j ≤ matrixLinearDef_290 s m κ d q t ∧
      artinGaloisDef (Algebra.norm ℤ (z (norm_iff_lem (wittSubspaceDef_336 q t) j))) ≤ wittSubspaceDef_702 d q m h / 5 ∧
      0 ≤ absDef_528 d q (wittSubspaceDef_336 q t) s (wittSubspaceDef_312 s q t) m κ τ j ∧
      absDef_528 d q (wittSubspaceDef_336 q t) s (wittSubspaceDef_312 s q t) m κ τ j + 1 / (matrixLinearDef_290 s m κ d q t : ℝ) ≤
        absDef_218 d q s (wittSubspaceDef_312 s q t) m κ j *
          (artinGaloisDef (Algebra.norm ℤ (z (norm_iff_lem (wittSubspaceDef_336 q t) j))) / wittSubspaceDef_702 d q m h) := by
    intro j hj
    refine ⟨hgk j (by omega), h_step_hyp_46040 _, ?_⟩
    cases j with
    | zero =>
      obtain ⟨matrixLinearDef_936, g1⟩ := h_eq_hyp_9156 d q t s m κ h o A (IsPrimeSpectrumIdealNormIdealLtPred10 q G a b) (fun y => logHeightFinrankDef_2 (z y) / wittSubspaceDef_702 d q m h)
        hd hq (by linarith) h_le_hyp_1724 h_le_hyp_11388 fd.mean.1 fd.mean.2 hN
      rw [← hτ] at matrixLinearDef_936 g1
      exact ⟨matrixLinearDef_936, g1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right fd.lead h_lt_hyp_1466.le)
        (Nat.cast_nonneg _))⟩
    | succ j =>
      obtain ⟨matrixLinearDef_936, g1⟩ := h_step_hyp_29920 d q t s m κ h o A (fun y => logHeightFinrankDef_2 (z y) / wittSubspaceDef_702 d q m h) hd hq (by linarith) h_le_hyp_1724 h_dvd_hyp_98
        fd.mean.1 fd.mean.2 (j + 1) (by omega) (by omega)
      rw [← hτ] at matrixLinearDef_936 g1
      exact ⟨matrixLinearDef_936, g1.trans (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right fd.norm_a h_lt_hyp_1466.le)
        (Nat.cast_nonneg _))⟩
  obtain ⟨hs₀, hn₀, hM, hΔ, h_step_hyp_21172⟩ := fd.ne
  have h_ne_zero_hyp_806 : s₀ * n₀ * M * Algebra.norm ℤ Δ * Algebra.norm ℤ (z CoreArithmeticNs2806.coreArithmeticDef_472) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hs₀ hn₀) hM) (Algebra.norm_ne_zero_iff.2 hΔ))
      (Algebra.norm_ne_zero_iff.2 h_step_hyp_21172)
  have h_step_hyp_53524 : artinGaloisDef (s₀ * n₀ * M * Algebra.norm ℤ Δ * Algebra.norm ℤ (z CoreArithmeticNs2806.coreArithmeticDef_472)) ≤
      matrixLinearDef_290 s m κ d q t * wittSubspaceDef_702 d q m h := by
    have e1 := log_abs_le_lem_66 (s₀ * n₀ * M * Algebra.norm ℤ Δ) (Algebra.norm ℤ (z CoreArithmeticNs2806.coreArithmeticDef_472))
    have e2 := log_abs_le_lem_66 (s₀ * n₀ * M) (Algebra.norm ℤ Δ)
    have matrix_linear_eq_lem_9940 := log_abs_le_lem_66 (s₀ * n₀) M
    have matrix_linear_eq_lem_662 := log_abs_le_lem_66 s₀ n₀
    obtain ⟨c1, c2, matrix_linear_eq_lem_12938, combinatoricsGraphDef_634⟩ := fd.const
    have h_step_hyp_12644 : (1 : ℝ) ≤ wittSubspaceDef_336 q t := by exact_mod_cast (by omega : 1 ≤ wittSubspaceDef_336 q t)
    have h_eq_hyp_2988 : artinGaloisDef s₀ ≤ wittSubspaceDef_336 q t * artinGaloisDef s₀ := le_mul_of_one_le_left (log_le_lem_1324 _) h_step_hyp_12644
    have h_step_hyp_322 : artinGaloisDef (Algebra.norm ℤ Δ) ≤ d * logHeightFinrankDef_2 Δ := by
      have := finrank_le_lem_26 Δ
      rwa [h_diff_hyp_104] at this
    have h_le_hyp_8406 : d * logHeightFinrankDef_2 Δ ≤ d * o := mul_le_mul_of_nonneg_left combinatoricsGraphDef_634 (by linarith)
    have combinatoricsGraphDef_290 : d * logHeightFinrankDef_2 (z CoreArithmeticNs2806.coreArithmeticDef_472) ≤ d * (h + o) := mul_le_mul_of_nonneg_left fd.point.1 (by linarith)
    have h_le_hyp_3500 : d * o ≤ d * h := mul_le_mul_of_nonneg_left h_le_hyp_10100 (by linarith)
    have h_le_hyp_7752 : wittSubspaceDef_702 d q m h ≤ matrixLinearDef_290 s m κ d q t * wittSubspaceDef_702 d q m h :=
      le_mul_of_one_le_left h_lt_hyp_1466.le (by linarith)
    linarith [norm_le_lem_1184 CoreArithmeticNs2806.coreArithmeticDef_472]
  obtain ⟨p, hp, σ, h_not_hyp_164, hkp, hσ, h_step_hyp_14332⟩ := hO F h_diff_hyp_104 (wittSubspaceDef_702 d q m h) z
    (mvpolyPolyAbsDef_2 (𝓞 F) (wittSubspaceDef_336 q t) (wittSubspaceDef_242 q m) G' s₀ n₀ M) (norm_iff_lem (wittSubspaceDef_336 q t))
    (absDef_218 d q s (wittSubspaceDef_312 s q t) m κ) τ (absDef_528 d q (wittSubspaceDef_336 q t) s (wittSubspaceDef_312 s q t) m κ τ) _
    (by linarith) (by change (Q : ℝ) * discrLogAbsDef_6 F ≤ _; linarith) h_log_hyp_144 hrel hst h_ne_zero_hyp_806 h_step_hyp_53524
  obtain ⟨h_step_hyp_61374, u, w, h_step_hyp_5512, h_step_hyp_22856⟩ := fd.matrix_linear_eq_lem_10600
  obtain ⟨PolynomialRingsNs2010, sumDef_264, hconst⟩ := h_step_hyp_51340 hR F p d q σ hσ G' s₀ n₀ M Δ h_step_hyp_61374 u w (by omega) fd.IsMvpolyPolySuppLePred16 h_step_hyp_5512 h_step_hyp_22856
    (fun hdvd => h_not_hyp_164 (hdvd.mul_right _))
  obtain ⟨e, he⟩ := hA q s (wittSubspaceDef_312 s q t) m κ d (wittSubspaceDef_336 q t) (matrixLinearDef_290 s m κ d q t) hc hd hq norm_le_lem_480 hl le_rfl p
    hkp PolynomialRingsNs2010 τ (fun x => (hwt x).2.2)
  have h_step_hyp_37434 := h_step_hyp_24034 F p (MatrixLinearNs370.AlgClosureLoc6 p) d q (wittSubspaceDef_336 q t) m (wittSubspaceDef_242 q m) σ G' s₀ n₀ M PolynomialRingsNs2010 sumDef_264 hconst
  rw [submoduleWittMvpolyDef_10, ← h_step_hyp_37434] at he
  exact h_le_hyp_9524 F p d (wittSubspaceDef_336 q t) m σ z e hσ (fun hdvd => h_not_hyp_164 (hdvd.mul_left _)) (h_step_hyp_14332 _ he)

end Arithmetic2.WittSubspaceNs82
