module

public import Proofs.ConvexMeasure.ConvexMeasureNs1734CardNonempty2
public import Proofs.MatrixLinear.MatrixLinearNs2300MatrixLinear1606
public import Proofs.ConvexMeasure.CoreArithmeticNs2200ConvexMeasureNs848
public import Proofs.CoreArithmetic.CoreArithmeticNs3172Inj98
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasure756
public import Proofs.CoreArithmetic.CoreArithmeticNs278CoreArithmeticLe
public import Proofs.ConvexMeasure.CoreArithmeticNs2200Mono
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureLtPart4

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52

def IsConvexMeasureExistsPred160 (c : ℕ) (Θ : ℝ) (M k' : ℕ) (h ϖ : ℝ) (t : ℝ≥0) (T : ℝ) : ℝ :=
  Θ ^ c * M * (k' * h * t * ϖ + h ^ 2 + M * k' ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) + k' ^ 2 * (t : ℝ) ^ 2 / T)

theorem convex_measure_le_lem_3734 (hS : IsExpGaloisExistsPred) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c →
    ∀ {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {h η : ℝ} {m : ℕ} {k₀ k₁ : ℤ} {lo U zc z Θ : ℝ}
    {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_hyp_49496] [Nonempty σ]
    {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {f : σ → ℤ → ℕ} {A : ℝ≥0} {q : σ → ℕ} [∀ α, NeZero (q α)] {a : ℕ} {k : ℕ}
    {ν : Fin k → ℤ} {Hn J ϖ lam : ℝ} {t : ℝ≥0} {D R o ε : ℝ} (hH : MatrixLinearNs104 sc h η m k₀ k₁ e f A q a ν Hn J ϖ lam t),
    ConvexMeasureNs1330 c Θ sc h η (Fintype.card σ) → sc.T ^ c ≤ (t : ℝ) →
    ConvexMeasureNs848 w sc h η m k₀ k₁ lo (U + 30 * Real.log sc.T) zc →
    (∀ α, ((m : ℝ) + 1) * Real.log 5 + c * Real.log sc.T ≤ Real.log (q α)) → lo ≤ 3 * Θ →
    (∀ α, 20 * Θ + c * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn) →
    U + 30 * Real.log sc.T ≤ sc.T ^ (1 / 1000 : ℝ) →
    (∀ α, Real.log (q α) ≤ z) → z ≤ Θ → (m : ℝ) ≤ Θ → Real.log (2 * Hn) ≤ Θ →
    ∀ (s : AbelianHeightsNs16 w sc h η (convexMeasureDef_650 A f) q D R o ε),
    ∀ X₀ : towerBound → Box q, MatrixLinearNs1134 X₀ →
      ∃ D' : ConvexMeasureNs2026.Data2 w.A.M ⌊sc.T ^ (1 / 100 : ℝ)⌋₊,
        (∀ v, D'.MatrixLinearNs2764 ((ν v : ℚ), (1 : ℚ))) ∧
        (∀ (ℓ : Nat.Primes) (p : ℕ), ∑ u : ZMod ℓ, AnalyticZeroFree.CoreArithmeticNs28 ℓ D'.matrixLinearDef_38 u p ≤
          IsConvexMeasureExistsPred160 c₀ Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) ∧
        ∀ v, dist (t • (e.IsLogNeZeroPred (ν v) s.y).Y X₀)
            (((⌊sc.T ^ (1 / 100 : ℝ)⌋₊ : ℝ≥0))⁻¹ • D'.matrixLinearDef_38.convex_measure_eq_lem_120 ((ν v : ℚ), (1 : ℚ))) ≤
          t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
            Real.sqrt (IsConvexMeasureExistsPred160 c₀ Θ (Fintype.card σ) ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ h ϖ t sc.T) /
              ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ := by
  obtain ⟨artinGaloisDef_132, hcx⟩ := inj_le_lem_30 hS
  obtain ⟨ce, hce⟩ := PolynomialRingsNs34.exact hS
  obtain ⟨cn, core_arithmetic_mem_lem_832⟩ := CoreArithmeticNs278.core_arithmetic_le_lem_592 hS
  obtain ⟨cs, hcs⟩ := card_nonempty_lem_2 (artinGaloisDef_132 + ce + cn + 1)
  refine ⟨5 * (artinGaloisDef_132 + ce + cn + 1) + 2 + cs, fun c hc => ?_⟩
  intro w sc h η m k₀ k₁ lo U zc z Θ σ Pl h_step_hyp_49496 _ _ _ _ _ _ e f A q _ a k ν Hn J ϖ lam t D R o ε hH hE htc hSup
    hfl hlo hU hUT hqz h_step_hyp_57702 h_le_hyp_6188 h_step_hyp_49210 s X₀ h_step_hyp_40824
  set c' := artinGaloisDef_132 + ce + cn + 1 with hc'
  have val_fld_5458 : (10 : ℝ) ^ 5000 ≤ sc.T := hH.polynomial_rings_exists_lem_300.1
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) val_fld_5458
  have val_fld_2864 : (0 : ℝ) < sc.T := lt_of_lt_of_le one_pos val_fld_5822
  have h_mem_hyp_1064 : (1 : ℝ) ≤ sc.T ^ c := one_le_pow₀ val_fld_5822
  have h_step_hyp_26740 : 1 ≤ h := le_trans h_mem_hyp_1064 hE.polynomial_rings_le_lem_1844
  have hh : 0 < h := lt_of_lt_of_le one_pos h_step_hyp_26740
  have core_arithmetic_eq_lem_1284 : (1 : ℝ) ≤ (t : ℝ) := le_trans h_mem_hyp_1064 htc
  have h_val_eq_hyp_8 : (1 : ℝ≥0) ≤ t := by exact_mod_cast core_arithmetic_eq_lem_1284
  have h_log_height_hyp_12 : 0 ≤ Real.log sc.T := Real.log_nonneg val_fld_5822
  have h_log_le_hyp_570 : (5000 : ℝ) * Real.log 10 ≤ Real.log sc.T := by
    have h1 : Real.log ((10 : ℝ) ^ 5000) ≤ Real.log sc.T := Real.log_le_log (by positivity) val_fld_5458
    rw [Real.log_pow] at h1
    exact_mod_cast h1
  have h_le_hyp_13692 : (10 : ℝ) ^ 50 ≤ sc.T ^ (1 / 100 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) val_fld_5458 (by norm_num : (0 : ℝ) ≤ 1 / 100)
    have h2 : ((10 : ℝ) ^ 5000) ^ (1 / 100 : ℝ) = (10 : ℝ) ^ 50 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    exact h2 ▸ h1
  have val_fld_4290 : 3 ≤ sc.G := le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) (le_trans val_fld_5458 sc.polynomial_rings_le_lem_1844)
  clear val_fld_5458
  have h_le_hyp_10756 : 12 ≤ Θ := by
    have h_step_hyp_48100 : (1 : ℝ) ≤ Real.log 10 := by
      rw [Real.le_log_iff_exp_le (by norm_num)]
      exact Real.exp_one_lt_d9.le.trans (by norm_num)
    have := hE.log_le_lem_1572
    linarith
  have h_le_hyp_3378 : (1 : ℝ) ≤ Hn := by
    have h3 := hH.artin_galois_le_lem_1336
    have core_arithmetic_eq_lem_15176 := hH.nodes ⟨0, by omega⟩
    exact le_trans (by exact_mod_cast core_arithmetic_eq_lem_15176.1) core_arithmetic_eq_lem_15176.2
  have h_card_le_hyp_276 : (cs : ℝ) * Real.log sc.T ≤ c * Real.log sc.T :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : cs ≤ c)) h_log_height_hyp_12
  have h_eq_hyp_7252 : ∀ α, ((m : ℝ) + 1) * Real.log 5 + cs * Real.log sc.T ≤ Real.log (q α) := fun α => by
    linarith [hfl α]
  have hU' : ∀ α, 20 * Θ + cs * Real.log sc.T ≤ U - Real.log (q α) - Real.log Hn := fun α => by
    linarith [hU α]
  obtain ⟨g, Q, hQ, hβ, hη, h_step_hyp_6722, hG, hCS, hQb, matrix_eq_zero_lem_168⟩ :=
    hcs hH (ConvexMeasureNs1330.mono (by omega) hE) hSup h_eq_hyp_7252 hlo hU' hUT h_le_hyp_3378
  haveI := hQ
  let matrixLinearDef_602 : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (convexMeasureDef_770 h η (convexMeasureDef_650 A f) α) := fun α => (matrix_eq_zero_lem_168 α).some
  set k' := ⌊sc.T ^ (1 / 100 : ℝ)⌋₊ with hk'
  have prop_fld_1940 : 3 ≤ k' := Nat.le_floor (by push_cast; exact le_trans (le_trans (by norm_num : (3 : ℝ) ≤ 10) (le_self_pow₀ (by norm_num) (by norm_num))) h_le_hyp_13692)
  have h_le_hyp_13600 : (k' : ℝ) ≤ sc.T ^ ((1 : ℝ) / 100) := Nat.floor_le (by positivity)
  have hkk' : (k : ℝ) ≤ k' := by
    have h1 : sc.T ^ (1 / 1000 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
    exact_mod_cast Nat.le_floor (hH.mvpoly_poly_le_lem_180.trans h1)
  have h_lt_hyp_1866 : (0 : ℝ) < k' := by exact_mod_cast (by omega : 0 < k')
  have hsupp : ∀ α j μ, convexMeasureDef_770 h η (convexMeasureDef_650 A f) α j μ ≠ 0 → h ≤ μ ∧ μ ≤ 19 / 10 * h := by
    intro α j μ coeff_ne_zero_of_val_lem
    obtain ⟨i, hi, hμ⟩ := hCS.supp α j μ coeff_ne_zero_of_val_lem
    rw [Finset.mem_Ico] at hi
    have hb := CoreArithmeticNs3172.core_arithmetic_le_of_exp_lem_20 (g := g) (K := k₁) (by rw [hη]; exact hH.ratio)
      (by simpa using hi.2) hμ
    rw [hβ] at hb
    exact hb
  have h_lt_hyp_1466 : (0 : ℝ) ≤ J := by linarith [hH.combinatorics_graph_le_lem_480]
  have val_fld_2332 : PolynomialRingsNs34.IsConvexMeasureLePred28 e q 1 J := fun π => by
    have h1 := hH.abelian_heights_eq_lem_3072 π
    have h2 : (1 : ℝ) * J * q (e.lo π) ≤ Hn * J * q (e.lo π) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h_le_hyp_3378 h_lt_hyp_1466) (Nat.cast_nonneg _)
    linarith
  have h_log_le_hyp_292 : Real.log Hn ≤ Θ :=
    le_trans (Real.log_le_log (by linarith) (by linarith)) h_step_hyp_49210
  have h_le_hyp_6660 : 0 ≤ Θ := by linarith
  have h_log_hyp_514 : ∀ α, Real.log (Q α) ≤ 12 * Θ := fun α => by
    have := (hQb α).2.2 z hqz
    linarith
  have h_le_hyp_7274 : (m : ℝ) ≤ 12 * Θ := by linarith
  have h_log_le_hyp_448 : sc.n * Real.log sc.Y ≤ 12 * Θ := by linarith [hE.log_le_fld_74]
  have h_log_hyp_458 : Real.log (Hn + k') ≤ 12 * Θ := by
    have hT' : (1 : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) := le_trans (one_le_pow₀ (by norm_num)) h_le_hyp_13692
    have hle : Hn + k' ≤ (2 * Hn) * sc.T ^ (1 / 100 : ℝ) := by
      have h1 := Nat.floor_le (a := sc.T ^ (1 / 100 : ℝ)) (by positivity)
      have h2 : Hn ≤ Hn * sc.T ^ (1 / 100 : ℝ) := le_mul_of_one_le_right (by linarith) hT'
      have h3 : sc.T ^ (1 / 100 : ℝ) ≤ Hn * sc.T ^ (1 / 100 : ℝ) := le_mul_of_one_le_left (by positivity) h_le_hyp_3378
      have h4 : (2 * Hn) * sc.T ^ (1 / 100 : ℝ) = Hn * sc.T ^ (1 / 100 : ℝ) + Hn * sc.T ^ (1 / 100 : ℝ) := by ring
      rw [h4]
      linarith
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow val_fld_2864] at h1
    have := hE.log_le_lem_1572
    linarith
  obtain ⟨α₀⟩ := (inferInstance : Nonempty σ)
  have h_step_hyp_16768 : Real.log (g.β * sc.T) ≤ 12 * Θ := by
    have h_ne_zero_hyp_604 := hCS.prop_fld_720 α₀
    have h_le_hyp_11368 : 1 ≤ sc.Y ^ sc.n := one_le_pow₀ (by linarith [(AnalyticZeroFree.CoreArithmeticNs3364.log_le_lem_1206 sc).1])
    have hb1 : 1 ≤ g.β * sc.T := by rw [hβ]; exact one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
    have h2 : (g.β * sc.T) ^ c' ≤ Q α₀ :=
      le_trans (le_mul_of_one_le_left (by positivity) h_le_hyp_11368) h_ne_zero_hyp_604
    have hl := Real.log_le_log (by positivity) h2
    rw [Real.log_pow] at hl
    have h_ne_zero_hyp_608 : 0 ≤ Real.log (g.β * sc.T) := Real.log_nonneg hb1
    have h3 : Real.log (g.β * sc.T) ≤ (c' : ℝ) * Real.log (g.β * sc.T) :=
      le_mul_of_one_le_left h_ne_zero_hyp_608 (by exact_mod_cast (by omega : 1 ≤ c'))
    linarith [h_log_hyp_514 α₀]
  have h_ne_zero_hyp_1974 : ∀ u : Fin k', CoreArithmeticNs3172.injDef_98 Hn u ≠ 0 ∧ CoreArithmeticNs3172.injDef_98 Hn u ≠ 1 :=
    fun u => by
      have := CoreArithmeticNs3172.core_arithmetic_le_lem_172 h_le_hyp_3378 u
      omega
  have h_step_hyp_4012 : 4 * (19 / 10 * h) ≤ (k' : ℝ) * t := by
    have h1 := hH.convex_measure_le_lem_2478
    rw [hH.log_abs_sum_mem_lem_4] at h1
    have h2 : (k : ℝ) * t ≤ k' * t := mul_le_mul_of_nonneg_right hkk' (by positivity)
    linarith
  have val_fld_2938 : 1 ≤ sc.G := le_trans val_fld_5822 sc.polynomial_rings_le_lem_1844
  have hΛ : ((t : ℝ) * sc.G * sc.T) ^ c' ≤ sc.ω.Λ := by
    have h_mem_hyp_2814 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
    have h_step_hyp_47188 : h ≤ sc.G :=
      le_trans (le_trans (le_mul_of_one_le_right hh.le val_fld_5822) (le_self_pow₀ h_mem_hyp_2814 (by omega))) hE.prop_fld_2206
    have h_le_hyp_7066 : (t : ℝ) ≤ sc.G := le_trans hH.matrix_linear_le_lem_810 h_step_hyp_47188
    have h3 : (t : ℝ) * sc.G * sc.T ≤ sc.G ^ 3 := by
      have := sc.polynomial_rings_le_lem_1844
      calc (t : ℝ) * sc.G * sc.T ≤ sc.G * sc.G * sc.G := by gcongr
        _ = sc.G ^ 3 := by ring
    calc ((t : ℝ) * sc.G * sc.T) ^ c' ≤ (sc.G ^ 3) ^ c' := pow_le_pow_left₀ (by positivity) h3 c'
      _ = sc.G ^ (3 * c') := by rw [← pow_mul]
      _ ≤ sc.G ^ c := pow_le_pow_right₀ val_fld_2938 (by omega)
      _ ≤ sc.ω.Λ := hE.prop_fld_1654
  set Rx : ℕ := ⌈(t : ℝ) * sc.G ^ 5⌉₊ + 2 with h_step_hyp_37832
  have hR1 : (t : ℝ) * sc.G ^ 5 + 2 ≤ Rx := by
    rw [h_step_hyp_37832]
    push_cast
    linarith [Nat.le_ceil ((t : ℝ) * sc.G ^ 5)]
  have h_le_hyp_668 : (Rx : ℝ) ≤ sc.G ^ 7 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ (t : ℝ) * sc.G ^ 5)
    have h_le_hyp_7066 : (t : ℝ) ≤ sc.G := by
      have h_mem_hyp_2814 : 1 ≤ h * sc.T := one_le_mul_of_one_le_of_one_le h_step_hyp_26740 val_fld_5822
      exact le_trans hH.matrix_linear_le_lem_810 (le_trans (le_trans (le_mul_of_one_le_right hh.le val_fld_5822)
        (le_self_pow₀ h_mem_hyp_2814 (by omega))) hE.prop_fld_2206)
    have h2 : (t : ℝ) * sc.G ^ 5 ≤ sc.G ^ 6 := by
      have : (t : ℝ) * sc.G ^ 5 ≤ sc.G * sc.G ^ 5 := mul_le_mul_of_nonneg_right h_le_hyp_7066 (by positivity)
      linarith [show sc.G * sc.G ^ 5 = sc.G ^ 6 by ring]
    have h3 : 3 ≤ sc.G ^ 6 := le_trans val_fld_4290 (le_self_pow₀ val_fld_2938 (by norm_num))
    have h4 : sc.G ^ 7 = sc.G ^ 6 * sc.G := by ring
    have h5 : sc.G ^ 6 * 3 ≤ sc.G ^ 6 * sc.G := mul_le_mul_of_nonneg_left val_fld_4290 (by positivity)
    rw [h_step_hyp_37832]
    push_cast
    linarith
  obtain ⟨derivCoeffNatDegDef, h_eq_hyp_986, h_le_hyp_866, hDz⟩ := hcx c' (by omega) w sc g h_step_hyp_6722 hG e (convexMeasureDef_770 h η (convexMeasureDef_650 A f)) m 0 k₁.toNat 5
    q Q (Hn + k') hCS matrixLinearDef_602 (CoreArithmeticNs3172.injDef_98 Hn) (CoreArithmeticNs3172.inj_lt_lem_18 Hn)
    (fun u => CoreArithmeticNs3172.abs_le_lem_960 h_le_hyp_3378 u) t h_val_eq_hyp_8 Rx hR1 h_le_hyp_668 X₀ h_step_hyp_40824
  obtain ⟨h_step_hyp_30152, h_step_hyp_26934⟩ := hce c' (by omega) w sc g h_step_hyp_6722 hG e (convexMeasureDef_770 h η (convexMeasureDef_650 A f)) m 0 k₁.toNat 5 q Q
    (Hn + k') hCS h (19 / 10 * h) hsupp (le_refl _) (by linarith) J (by linarith [hH.combinatorics_graph_le_lem_480]) val_fld_2332 (12 * Θ) h_le_hyp_7274
    h_log_hyp_514 h_log_le_hyp_448 h_log_hyp_458 h_step_hyp_16768 matrixLinearDef_602 (CoreArithmeticNs3172.injDef_98 Hn) (CoreArithmeticNs3172.inj_lt_lem_18 Hn) prop_fld_1940 h_le_hyp_13600
    (fun u => CoreArithmeticNs3172.abs_le_lem_960 h_le_hyp_3378 u) h_ne_zero_hyp_1974 t h_val_eq_hyp_8 hH.matrix_linear_le_lem_810 h_step_hyp_4012 hΛ X₀ h_step_hyp_40824 derivCoeffNatDegDef h_eq_hyp_986
    (fun u => by rw [h_le_hyp_866 u]; exact ⟨hR1, h_le_hyp_668⟩) hDz
  have hsq : Real.sqrt (10 * Real.log J / J) = ϖ := by
    rw [← hH.val_fld_5384]
    exact Real.sqrt_sq hH.prop_fld_518
  have h_sum_hyp_8 : ∀ x : ℝ, x ≤ (12 * Θ) ^ c' * Fintype.card σ * (k' * (19 / 10 * h) * t * Real.sqrt (10 * Real.log J / J) +
      (19 / 10 * h) ^ 2 + Fintype.card σ * k' ^ 2 * (t : ℝ) ^ ((3 : ℝ) / 2) + k' ^ 2 * (t : ℝ) ^ 2 / sc.T) →
      x ≤ IsConvexMeasureExistsPred160 (5 * c' + 2 + cs) Θ (Fintype.card σ) k' h ϖ t sc.T := fun x hx => by
    rw [hsq] at hx
    exact hx.trans (CoreArithmeticNs3172.core_arithmetic_le_lem_4212 h_le_hyp_10756 (by omega) (Fintype.card σ) k' t (by positivity) (by linarith)
      hH.prop_fld_518 val_fld_2864)
  refine ⟨derivCoeffNatDegDef, fun v => ?_, fun ℓ p => h_sum_hyp_8 _ (h_step_hyp_30152 ℓ p), fun v => ?_⟩
  · refine ⟨fun h0 => by simpa using congrArg Prod.snd h0, fun u => ?_⟩
    have hlt : (ν v : ℝ) < (CoreArithmeticNs3172.injDef_98 Hn u : ℝ) :=
      lt_of_le_of_lt (hH.nodes v).2 (CoreArithmeticNs3172.core_arithmetic_lt_lem_246 Hn u)
    have coeff_ne_zero_of_val_lem : ν v ≠ CoreArithmeticNs3172.injDef_98 Hn u := by
      intro h0
      rw [h0] at hlt
      exact lt_irrefl _ hlt
    have h_ne_zero_hyp_1020 : ((ν v : ℤ) : ℚ) - (CoreArithmeticNs3172.injDef_98 Hn u : ℚ) ≠ 0 := by
      rw [sub_ne_zero]
      exact_mod_cast coeff_ne_zero_of_val_lem
    simp only [ConvexMeasureNs2026.Data2.matrix_linear_prop_of_mvpoly_poly_lem_16, h_eq_hyp_986 u]
    simp [convexMeasureDef_306]
    first
      | exact coeff_ne_zero_of_val_lem
      | (intro h0; apply h_ne_zero_hyp_1020; linarith)
      | (intro h0; apply coeff_ne_zero_of_val_lem; linarith)
      | (intro h0; apply coeff_ne_zero_of_val_lem; exact_mod_cast (by linarith : ((ν v : ℤ) : ℚ) = (CoreArithmeticNs3172.injDef_98 Hn u : ℚ)))
  · have hv1 := hH.nodes v
    have h_le_hyp_3446 : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
    have h_abs_hyp_158 : |((ν v : ℤ) : ℝ)| ≤ Hn + k' := by
      rw [abs_of_nonneg (by exact_mod_cast (by omega : (0 : ℤ) ≤ ν v))]
      linarith [hv1.2]
    have coeff_ne_zero_of_val_lem : ∀ u : Fin k', ν v ≠ CoreArithmeticNs3172.injDef_98 Hn u := fun u h0 => by
      have hlt := lt_of_le_of_lt hv1.2 (CoreArithmeticNs3172.core_arithmetic_lt_lem_246 Hn u)
      rw [h0] at hlt
      exact lt_irrefl _ hlt
    have hF := h_sum_hyp_8 _ (h_step_hyp_26934 (ν v) h_abs_hyp_158 coeff_ne_zero_of_val_lem)
    have d1 : dist ((e.IsLogNeZeroPred (ν v) s.y).Y X₀) ((e.IsLogNeZeroPred (ν v) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988)).Y X₀) ≤
        ε * Real.sqrt (Fintype.card σ) :=
      (PolynomialRingsNs52.MatrixLinearExpansionNs.convex_measure_prop_lem_130 1 _ (PolynomialRingsNs52.MatrixLinearExpansionNs.tensorLiouvilleDef_10 _ s.sum_ne_zero_of_abs_lem)) X₀ h_step_hyp_40824
    have d2 := core_arithmetic_mem_lem_832 c' (by omega) w sc g h_step_hyp_6722 hG e (convexMeasureDef_770 h η (convexMeasureDef_650 A f)) m 0 k₁.toNat 5 q Q (Hn + k') hCS matrixLinearDef_602
      s.ζ s.good (v := ν v) (by have := hv1.1; omega) hv1.2 (by linarith) hH.combinatorics_graph_le_lem_480 hH.abelian_heights_eq_lem_3072 hH.val_fld_5384 hH.prop_fld_518 X₀ h_step_hyp_40824
    have d3 := le_trans (le_abs_self _) (Real.abs_le_sqrt hF)
    have h_ne_zero_hyp_550 : (k' : ℝ≥0) ≠ 0 := by exact_mod_cast (by omega : k' ≠ 0)
    have hC : t • (PolynomialRingsNs34.matrixLinearDef_1364 e (fun α => (matrixLinearDef_602 α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v) q).Y X₀ =
        (k' : ℝ≥0)⁻¹ • (((k' : ℝ≥0) * t) • (PolynomialRingsNs34.matrixLinearDef_1364 e (fun α => (matrixLinearDef_602 α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v) q).Y X₀) := by
      rw [smul_smul, ← mul_assoc, inv_mul_cancel₀ h_ne_zero_hyp_550, one_mul]
    have det_eq_lem_342 := dist_triangle4 (t • (e.IsLogNeZeroPred (ν v) s.y).Y X₀)
      (t • (e.IsLogNeZeroPred (ν v) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988)).Y X₀)
      (t • (PolynomialRingsNs34.matrixLinearDef_1364 e (fun α => (matrixLinearDef_602 α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v) q).Y X₀)
      ((k' : ℝ≥0)⁻¹ • derivCoeffNatDegDef.matrixLinearDef_38.convex_measure_eq_lem_120 ((ν v : ℚ), (1 : ℚ)))
    have e1 := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem t ((e.IsLogNeZeroPred (ν v) s.y).Y X₀)
      ((e.IsLogNeZeroPred (ν v) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988)).Y X₀)
    have e2 := PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem t ((e.IsLogNeZeroPred (ν v) (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (s.ζ α).toConvexMeasureNs1988)).Y X₀)
      ((PolynomialRingsNs34.matrixLinearDef_1364 e (fun α => (matrixLinearDef_602 α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v) q).Y X₀)
    have matrix_linear_eq_lem_9940 : dist (t • (PolynomialRingsNs34.matrixLinearDef_1364 e (fun α => (matrixLinearDef_602 α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v) q).Y X₀)
        ((k' : ℝ≥0)⁻¹ • derivCoeffNatDegDef.matrixLinearDef_38.convex_measure_eq_lem_120 ((ν v : ℚ), (1 : ℚ))) =
        (k' : ℝ)⁻¹ * dist (derivCoeffNatDegDef.matrixLinearDef_38.convex_measure_eq_lem_120 ((ν v : ℚ), (1 : ℚ)))
          (((k' : ℝ≥0) * t) • (PolynomialRingsNs34.matrixLinearDef_1364 e (fun α => (matrixLinearDef_602 α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v) q).Y X₀) := by
      rw [hC, PlacedTensorLiouville.CoreArithmeticNs3666.convex_measure_eq_zero_lem, dist_comm]
      simp
    rw [e1, e2, matrix_linear_eq_lem_9940] at det_eq_lem_342
    have matrix_linear_exists_lem_1318 : (0 : ℝ) ≤ t := t.2
    have mvpoly_poly_eq_lem_1986 := mul_le_mul_of_nonneg_left d1 matrix_linear_exists_lem_1318
    have polynomial_rings_eq_lem_4406 := mul_le_mul_of_nonneg_left d2 matrix_linear_exists_lem_1318
    have polynomial_rings_eq_lem_3516 := mul_le_mul_of_nonneg_left d3 (inv_nonneg.2 h_le_hyp_3446)
    have eq : (t : ℝ) * (ε * Real.sqrt (Fintype.card σ)) +
        t * (9 * ϖ * Real.sqrt (Fintype.card σ) + 20 * Real.sqrt (Fintype.card σ) / sc.T) +
        (k' : ℝ)⁻¹ * Real.sqrt (IsConvexMeasureExistsPred160 (5 * c' + 2 + cs) Θ (Fintype.card σ) k' h ϖ t sc.T) =
        t * (ε + 9 * ϖ + 20 / sc.T) * Real.sqrt (Fintype.card σ) +
          Real.sqrt (IsConvexMeasureExistsPred160 (5 * c' + 2 + cs) Θ (Fintype.card σ) k' h ϖ t sc.T) / k' := by
      ring
    linarith

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1734
