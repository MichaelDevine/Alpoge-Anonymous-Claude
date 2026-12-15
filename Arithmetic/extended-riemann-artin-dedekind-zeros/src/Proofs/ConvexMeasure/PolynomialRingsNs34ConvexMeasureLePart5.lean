module
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.AnalyticZeroFreeFamilyArtinGalois72
public import Proofs.ConvexMeasure.ConvexMeasureNs298ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs1508ConvexMeasureLogPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.PolynomialRingsNs34

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.PolynomialRingsNs52

theorem convex_measure_le_lem_1532 {s G T R₁ D₁ L : ℝ} {c₁ c : ℕ} (hs1 : 1 ≤ s) (hG : 100 ≤ G) (val_fld_5822 : 1 ≤ T)
    (h_le_hyp_4002 : R₁ ≤ G ^ 7) (h_le_hyp_11480 : D₁ = 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * G ^ 2) (h_le_hyp_10952 : 0 ≤ R₁)
    (hc : 100 * (c₁ + 15) ≤ c) (hΛ : (s * G * T) ^ c ≤ L) : (s * (R₁ + D₁ + 1) * T) ^ 100 ≤ L := by
  have val_fld_2938 : (1 : ℝ) ≤ G := by linarith
  obtain ⟨Y, h_step_hyp_30266⟩ : ∃ Y : ℝ, Y = s * G * T := ⟨_, rfl⟩
  rw [← h_step_hyp_30266] at hΛ
  have hsG : G ≤ s * G := le_mul_of_one_le_left (by positivity) hs1
  have h_le_hyp_5220 : s * G ≤ s * G * T := le_mul_of_one_le_right (by positivity) val_fld_5822
  have h_le_hyp_11368 : (100 : ℝ) ≤ Y := by rw [h_step_hyp_30266]; linarith
  have h_mem_hyp_2608 : (1 : ℝ) ≤ Y := by linarith
  obtain ⟨M, h_step_hyp_46418⟩ : ∃ M : ℝ, M = 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) + 2 := ⟨_, rfl⟩
  have h_le_hyp_12944 : G ^ 2 ≤ G ^ 7 := pow_le_pow_right₀ val_fld_2938 (by norm_num)
  have h_le_hyp_11866 : (1 : ℝ) ≤ G ^ 7 := one_le_pow₀ val_fld_2938
  have hc0 : (0 : ℝ) ≤ ((c₁ + 2 : ℕ) : ℝ) + 3 := by positivity
  have prop_fld_1538 : 0 ≤ M := by rw [h_step_hyp_46418]; positivity
  have h1 : R₁ + D₁ + 1 ≤ M * G ^ 7 := by
    have hD : D₁ ≤ 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * G ^ 7 := by
      rw [h_le_hyp_11480]; gcongr
    have e1 : M * G ^ 7 = 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * G ^ 7 + 2 * G ^ 7 := by rw [h_step_hyp_46418]; ring
    rw [e1]; linarith
  have h_step_hyp_45920 : s ≤ s ^ 7 := le_self_pow₀ hs1 (by norm_num)
  have h_abs_le_hyp_42 : T ≤ T ^ 7 := le_self_pow₀ val_fld_5822 (by norm_num)
  have h2 : s * (R₁ + D₁ + 1) * T ≤ M * Y ^ 7 := by
    have e1 : Y ^ 7 = s ^ 7 * G ^ 7 * T ^ 7 := by rw [h_step_hyp_30266]; ring
    rw [e1]
    have hs0 : 0 ≤ s := by linarith
    have val_fld_2864 : 0 ≤ T := by linarith
    calc s * (R₁ + D₁ + 1) * T ≤ s * (M * G ^ 7) * T := by gcongr
      _ = M * (s * G ^ 7 * T) := by ring
      _ ≤ M * (s ^ 7 * G ^ 7 * T ^ 7) := by gcongr
  have h3 : M ≤ Y ^ (c₁ + 8) := by
    have hb := one_add_mul_le_pow (a := (99 : ℝ)) (by norm_num) (c₁ + 5)
    have e2 : (1 + 99 : ℝ) = 100 := by norm_num
    rw [e2] at hb
    have h_le_hyp_11280 : (100 : ℝ) ^ (c₁ + 8) = 100 ^ 3 * 100 ^ (c₁ + 5) := by ring
    have h_le_hyp_3054 : (100 : ℝ) ^ (c₁ + 8) ≤ Y ^ (c₁ + 8) := pow_le_pow_left₀ (by norm_num) h_le_hyp_11368 _
    have h4 : M ≤ (100 : ℝ) ^ (c₁ + 8) := by
      rw [h_le_hyp_11280, h_step_hyp_46418]; push_cast at hb ⊢; linarith
    linarith
  have h_step_hyp_61424 : 0 ≤ s * (R₁ + D₁ + 1) * T := by
    have : 0 ≤ D₁ := by rw [h_le_hyp_11480]; positivity
    have hs0 : 0 ≤ s := by linarith
    have val_fld_2864 : 0 ≤ T := by linarith
    positivity
  have h4 : s * (R₁ + D₁ + 1) * T ≤ Y ^ (c₁ + 15) := by
    have h_step_hyp_11512 : (0 : ℝ) ≤ Y ^ 7 := by positivity
    calc s * (R₁ + D₁ + 1) * T ≤ M * Y ^ 7 := h2
      _ ≤ Y ^ (c₁ + 8) * Y ^ 7 := by gcongr
      _ = Y ^ (c₁ + 15) := by rw [← pow_add]
  calc (s * (R₁ + D₁ + 1) * T) ^ 100 ≤ (Y ^ (c₁ + 15)) ^ 100 := by gcongr
    _ = Y ^ (100 * (c₁ + 15)) := by rw [← pow_mul, mul_comm]
    _ ≤ Y ^ c := pow_le_pow_right₀ h_mem_hyp_2608 hc
    _ ≤ L := hΛ

open Classical in
theorem zmod_lt_lem (c₁ : ℕ) : ∃ c₀ : ℕ, ∀ c : ℕ, c₀ ≤ c → ∀ {σ : Type} [Fintype σ] [DecidableEq σ]
    {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} (e : CombinatoricsGraphPairNs Unit Empty σ) {Q : σ → ℕ}
    [∀ α, NeZero (Q α)] {st : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (Q α) (st α))
    {k : ℕ} {ν : Fin k → ℤ} (hν : Function.Injective ν), 3 ≤ k → (k : ℝ) ≤ sc.T ^ (1 / 100 : ℝ) →
    ∀ {H : ℝ}, 1 ≤ H → (∀ v, (|ν v| : ℝ) ≤ H) → Real.log H ≤ sc.T ^ (1 / 100 : ℝ) →
    H * sc.T ^ c * Q (e.lo ()) ≤ Q (e.up ()) →
    ∀ σ' : ℝ≥0, 1 ≤ σ' → ((σ' : ℝ) * sc.G * sc.T) ^ c ≤ sc.ω.Λ →
    ∀ R : ℕ, (σ' : ℝ) * sc.G ^ 5 + 2 ≤ R → (R : ℝ) ≤ sc.G ^ 7 →
    ∀ s : ℤ, IsInjNeZeroPred ν (s, 1) → (|s| : ℝ) ≤ H → sc.e ≤ (sc.T ^ c)⁻¹ →
    ∀ B : towerBound → Box Q, MatrixLinearNs1134 B →
      sc.ω.ConvexMeasureNs2124 (1 / 8) (fun P =>
        ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ sc.n), CombinatoricsGraphNs150 sc.τ E (fun α => core_arithmetic_iff_lem_206 fun o => B o α) →
          (Function.Injective fun v => ((ν v : ℤ) : PrimeZmodPrimeStruct P)) → (∀ v, (((s - ν v : ℤ)) : PrimeZmodPrimeStruct P) ≠ 0) →
          ∀ z : OnePoint (PrimeZmodPrimeStruct P) → (w.A.res P).M.F,
            (∀ v, z (((ν v : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P)) =
              σ' • (w.cone_2 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω +
                  ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) * E (e.lo ()) ω) ⊞₂
                w.cone_2 P sc.n (st (e.lo ())) (E (e.lo ())))) →
            dist (w.A.primeDef_126 P ((polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v =>
                IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y B))
              (((k : ℝ≥0) * σ')⁻¹ • convexMeasureDef_844 (P : ℕ)
                (Finset.univ.image fun v => (((ν v : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) z
                (((s : ℤ) : PrimeZmodPrimeStruct P) : OnePoint (PrimeZmodPrimeStruct P))) ≤
              (sc.T ^ c₁)⁻¹ + 20 / σ') := by
  classical
  obtain ⟨coreArithmeticDef_2748, hA⟩ := ConvexMeasureNs298.core_arithmetic_ne_of_prime_zmod_lem (c₁ + 2)
  refine ⟨max coreArithmeticDef_2748 (100 * (c₁ + 30)), ?_⟩
  intro c hc σ _ _ w sc e Q _ st J k ν hν prop_fld_1940 h_mem_hyp_2636 H hH h_step_hyp_12624 h_log_hyp_368 hQ σ' hσ' hΛ R hR1 h_le_hyp_668 s hs h_exp_le_hyp_142 he B hB
  have h_step_hyp_61688 : coreArithmeticDef_2748 ≤ c := le_trans (le_max_left _ _) hc
  have h_le_hyp_13652 : 100 * (c₁ + 30) ≤ c := le_trans (le_max_right _ _) hc
  have hT : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_step_hyp_47444 : sc.T ≤ sc.G := sc.polynomial_rings_le_lem_1844
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := by linarith
  have val_fld_2938 : (1 : ℝ) ≤ sc.G := by linarith
  have hs1 : (1 : ℝ) ≤ (σ' : ℝ) := by exact_mod_cast hσ'
  have hs0 : (0 : ℝ) < (σ' : ℝ) := by linarith
  have h_le_hyp_5486 : sc.T ^ (1 / 100 : ℝ) ≤ sc.T := by
    calc sc.T ^ (1 / 100 : ℝ) ≤ sc.T ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
      _ = sc.T := Real.rpow_one _
  set o : ℝ := (sc.T ^ (c₁ + 2))⁻¹ with h_step_hyp_53020
  have val_fld_6406 : (10000 : ℝ) ≤ sc.T ^ 2 := by nlinarith
  have h_le_hyp_12684 : sc.T ^ 2 ≤ sc.T ^ (c₁ + 2) := pow_le_pow_right₀ val_fld_5822 (by omega)
  have h_step_hyp_45072 : (1 : ℝ) ≤ sc.T ^ c₁ := one_le_pow₀ val_fld_5822
  have h_le_hyp_1724 : 0 ≤ o := by positivity
  have h_le_hyp_766 : o ≤ (sc.T ^ 2)⁻¹ := inv_anti₀ (by positivity) h_le_hyp_12684
  have h_step_hyp_5654 : (sc.T ^ 2)⁻¹ ≤ 1 / 10000 := by rw [one_div]; exact inv_anti₀ (by norm_num) val_fld_6406
  have h_le_hyp_1830 : o ≤ 1 := by linarith
  have h_eq_hyp_1866 : 4 * o ≤ (sc.T ^ c₁)⁻¹ := by
    have h1 : o = (sc.T ^ c₁)⁻¹ * (sc.T ^ 2)⁻¹ := by rw [h_step_hyp_53020, pow_add, mul_inv]
    have h2 : 0 ≤ (sc.T ^ c₁)⁻¹ := by positivity
    rw [h1]; nlinarith
  have hA' := fun v => hA c h_step_hyp_61688 e J (u := ν v) hH (h_step_hyp_12624 v) hQ he B hB
  set R₁ : ℝ := ((R : ℝ) - 4) / σ' - o with h_step_hyp_34824
  set D₁ : ℝ := 10 ^ 6 * (((c₁ + 2 : ℕ) : ℝ) + 3) * sc.G ^ 2 with h_step_hyp_50876
  have h_le_hyp_860 : (σ' : ℝ) * (R₁ + o) = R - 4 := by
    rw [show R₁ + o = ((R : ℝ) - 4) / σ' by rw [h_step_hyp_34824]; ring]; field_simp
  have val_fld_2790 : sc.G ≤ sc.G ^ 4 := le_self_pow₀ val_fld_2938 (by norm_num)
  have val_fld_3692 : sc.G ^ 5 = sc.G * sc.G ^ 4 := by ring
  have h_step_hyp_51218 : sc.G ^ 5 - 2 ≤ ((R : ℝ) - 4) / σ' := by
    rw [le_div_iff₀ hs0]; nlinarith
  have h_le_hyp_13828 : 2 * sc.G + 1 ≤ R₁ := by
    have : 100 * sc.G ≤ sc.G ^ 5 := by nlinarith
    rw [h_step_hyp_34824]; nlinarith
  have h_le_hyp_12184 : 1 ≤ R₁ := by linarith
  have h_le_hyp_13018 : 0 ≤ D₁ := by positivity
  have h_step_hyp_53540 : (0 : ℝ) ≤ (R : ℝ) - 4 := by
    have hsG : sc.G ^ 5 ≤ (σ' : ℝ) * sc.G ^ 5 := le_mul_of_one_le_left (by positivity) hs1
    have h5 : sc.G ≤ sc.G ^ 5 := le_self_pow₀ val_fld_2938 (by norm_num)
    linarith
  have h_le_hyp_4002 : R₁ ≤ sc.G ^ 7 := by
    have : ((R : ℝ) - 4) / σ' ≤ (R : ℝ) - 4 := div_le_self h_step_hyp_53540 hs1
    rw [h_step_hyp_34824]; linarith
  have h_le_hyp_11818 : (k : ℝ) ≤ sc.T := h_mem_hyp_2636.trans h_le_hyp_5486
  have h_log_le_hyp_1044 : Real.log H ≤ sc.T := h_log_hyp_368.trans h_le_hyp_5486
  have h_le_hyp_6630 : (σ' : ℝ) * (R₁ + o) + 4 ≤ R := by linarith
  have h_le_hyp_8814 : (R : ℝ) ≤ σ' * (R₁ + o) + 5 := by linarith
  have h_le_hyp_10952 : 0 ≤ R₁ := by linarith
  obtain ⟨r, -, hr1, norm_le_lem_480⟩ := ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1508.convex_measure_prop_of_log_inj_lem_8 (w := w) (sc := sc) (Γ := Box Q)
    (by omega : 0 < k) h_le_hyp_11818 hν hH h_step_hyp_12624 h_log_le_hyp_1044 hs ⟨by simpa using h_exp_le_hyp_142, by simpa using hH⟩ hσ' h_le_hyp_12184 h_le_hyp_13018 h_le_hyp_1724 h_le_hyp_1830
    h_le_hyp_6630 h_le_hyp_8814 (convex_measure_le_lem_1532 hs1 (hT.trans h_step_hyp_47444) val_fld_5822 h_le_hyp_4002 h_step_hyp_50876 h_le_hyp_10952 (by omega) hΛ) (fun v => IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)) B hB
    (fun v => (hA' v).1 R₁ D₁ h_le_hyp_13828 (by rw [h_step_hyp_50876]))
  have hM := sc.ω.matrix_linear_mem_lem_1724 Finset.univ (fun _ => o) _ (fun v _ => (hA' v).2)
  refine ConvexMeasureNs10.ConvexMeasureNs2124.mono sc.ω (ConvexMeasureNs10.ConvexMeasureNs2124.core_arithmetic_eq_lem_264 sc.ω norm_le_lem_480 hM) ?_ ?_
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h_step_hyp_49120 : (k : ℝ) * o ≤ 1 / 100 := by
      have h1 : (k : ℝ) * o ≤ sc.T * (sc.T ^ 2)⁻¹ := by
        have : (0 : ℝ) ≤ k := by positivity
        calc (k : ℝ) * o ≤ sc.T * o := by gcongr
          _ ≤ sc.T * (sc.T ^ 2)⁻¹ := by gcongr
      have h2 : sc.T * (sc.T ^ 2)⁻¹ = sc.T⁻¹ := by
        field_simp
      have h3 : sc.T⁻¹ ≤ 1 / 100 := by rw [one_div]; exact inv_anti₀ (by norm_num) hT
      linarith
    have h_ideal_le_hyp_20 : 1 / sc.T ≤ 1 / 100 := by
      rw [one_div, one_div]; exact inv_anti₀ (by norm_num) hT
    linarith
  · intro P _ hP E hE hinj h_sum_hyp_34 z hz
    obtain ⟨hP1, hP2⟩ := hP
    have hsn : ∀ v, ((s : ℤ) : PrimeZmodPrimeStruct P) ≠ ((ν v : ℤ) : PrimeZmodPrimeStruct P) := by
      intro v h
      apply h_sum_hyp_34 v
      push_cast
      rw [h, sub_self]
    have h_eq_hyp_1326 := hP1 hinj ((s : ℤ) : PrimeZmodPrimeStruct P) hsn (by simp) _ z hz
    have core_arithmetic_eq_lem_15176 : ∀ v, dist (w.A.primeDef_126 P ((IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y B))
          (w.cone_2 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
            E (e.lo ()) ω) ⊞₂ w.cone_2 P sc.n (st (e.lo ())) (E (e.lo ()))) +
          |(w.cone_2 P sc.n (st (e.up ())) (fun ω => E (e.up ()) ω + ((ν v : ℤ) : ZMod ((P : ℕ) ^ sc.n)) *
            E (e.lo ()) ω) ⊞₂ w.cone_2 P sc.n (st (e.lo ())) (E (e.lo ()))).integrable_integral_eq_of_tendsto_lem| ≤ 2 * o := by
      intro v
      obtain ⟨h1, h2⟩ := hP2 v (Finset.mem_univ _) E hE
      linarith
    have core_arithmetic_exists_lem_758 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
    have h_sum_hyp_46 := Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => core_arithmetic_eq_lem_15176 v
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h_sum_hyp_46
    have h_eq_hyp_8746 := div_le_div_of_nonneg_right h_sum_hyp_46 core_arithmetic_exists_lem_758.le
    rw [mul_div_cancel_left₀ _ core_arithmetic_exists_lem_758.ne'] at h_eq_hyp_8746
    have hlip : dist (w.A.primeDef_126 P ((polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v =>
        IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y B)) (w.A.primeDef_126 P r) ≤ o + 10 / σ' := by
      have := (MatrixLinearNs110.convex_measure_le_lem_2554 P).dist_le_mul ((polynomial_rings_mem_of_has_deriv_deriv_lem hν (s, 1) σ' R fun v =>
        IsZmodZmodEqPred6 e (fun α => (J α).toArtinGaloisNs814.toConvexMeasureNs1988) (ν v)).Y B) r
      rw [NNReal.coe_one, one_mul] at this
      exact this.trans ((dist_comm _ _).le.trans hr1)
    calc _ ≤ _ := dist_triangle _ (w.A.primeDef_126 P r) _
      _ ≤ (o + 10 / σ') + ((2 * o) + o + 10 / σ') := by gcongr; exact h_eq_hyp_1326.trans (by gcongr)
      _ ≤ (sc.T ^ c₁)⁻¹ + 20 / σ' := by
        have : (20 : ℝ) / σ' = 10 / σ' + 10 / σ' := by ring
        linarith

end ArtinDedekindLSeries.PolynomialRingsNs34
