module
public import Proofs.ArtinGalois.ArtinGaloisNs724ArtinGaloisStruct606
public import Proofs.ArtinGalois.ArtinGaloisNs2476CoreArithmeticExists

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ArtinGaloisNs1508
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.ArtinGaloisNs66

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_lt_lem_236 : ∀ c : ℕ, ∃ c' : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c' →
    ∀ (m r : ℕ) (convexMeasureDef_462 : ℕ → (L ≃ₐ[ℚ] L)), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → 1 ≤ r → (r : ℝ) ≤ E.Z ^ 3 →
      ∃ G : CoreArithmeticNs3528 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) E.w.artinGaloisDef_1328, (G.q₀ : ℕ) = E.P ∧ G.n = r ∧ G.N = 2 ∧
        (∀ k, G.π k = ((G.q₀ : ℕ) : 𝓞 L)) ∧ G.M 0 = E.top ∧
        ArtinGaloisStruct632 E.w G c (CoreArithmeticNs3364.depth E.sc m) E.g E.p convexMeasureDef_462 ∧
        ∀ k < G.n, ConvexMeasureNs1540 E.w E.sc m (G.CoreArithmeticNs3984 k) ∧ ConvexMeasureNs1540 E.w E.sc m (G.M k) := by
  intro c
  refine ⟨c + 12, ?_⟩
  intro E h_step_hyp_2238 m r convexMeasureDef_462 hm1 h_mem_hyp_2948 hmn hr1 h_lin_indep_hyp_70
  obtain ⟨hcR, hZT, -⟩ := h_step_hyp_2238
  have h_ne_zero_hyp_1744 : 1 ≤ E.matrixDef_284 := by omega
  have hcc : c ≤ E.matrixDef_284 := by omega
  obtain ⟨IsConvexMeasureExistsPred82, h_step_hyp_29356, h_le_hyp_2190, core_arithmetic_eq_lem_3242, h_step_hyp_33460, h_le_hyp_9668⟩ := ArtinGaloisNs2476.core_arithmetic_exists_lem_20 E
  obtain ⟨h_le_hyp_9380, h_step_hyp_8332, h_le_hyp_84, h_le_hyp_3672⟩ := ArtinGaloisNs2476.artin_galois_le_lem_2362 E h_ne_zero_hyp_1744
  obtain ⟨h_le_hyp_11400, hY⟩ := ArtinGaloisNs2476.artin_galois_le_lem_1012 E h_ne_zero_hyp_1744
  obtain ⟨hN1, hN2⟩ := ArtinGaloisNs2476.mvpolyPolyIdealDef_196 E h_ne_zero_hyp_1744 h_mem_hyp_2948 h_lin_indep_hyp_70
  have hT : E.Z ^ 12 ≤ E.sc.T := le_trans (pow_le_pow_right₀ (by linarith) (by omega)) hZT
  obtain ⟨h_step_hyp_4510, h_step_hyp_4998, hu⟩ := ArtinGaloisNs2476.card_le_lem_178 E h_ne_zero_hyp_1744 hcc h_lin_indep_hyp_70 hT
  have hP0 : (0 : ℝ) < (E.P : ℝ) := by linarith
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by linarith
  have h_ne_hyp_196 : E.P ≠ 0 := (E.p.1.P).2.ne_zero
  have h_step_hyp_33870 : 4 * E.υ * r = 4 * (E.υ * r) := by ring
  rw [h_step_hyp_33870] at hN1
  have h_step_hyp_54678 : 2 * E.υ * r = 2 * (E.υ * r) := by ring
  have h_lt_hyp_1596 : (⌈E.Z ^ 5⌉₊ : ℝ) < E.Z ^ 5 + 1 := Nat.ceil_lt_add_one (by positivity)
  have h_le_hyp_13930 : E.Z ^ 5 + 1 ≤ E.Z ^ 5 * 3 / 2 := by
    have : (100 : ℝ) ≤ E.Z ^ 5 := le_trans IsConvexMeasureExistsPred82 (le_self_pow₀ (by linarith) (by norm_num))
    linarith
  have hB0 : NeZero (E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r)) := ⟨pow_ne_zero _ h_ne_hyp_196⟩
  have hR' : NeZero (E.P ^ ⌈E.Z ^ 2⌉₊) := ⟨pow_ne_zero _ h_ne_hyp_196⟩
  have h_step_hyp_7268 : ∀ k, NumberField.house ((((fun _ : ℕ => ((E.P : ℕ) : 𝓞 L)) k : 𝓞 L)) : L) ≤ (E.P : ℝ) := by
    intro k
    have : ((((E.P : ℕ) : 𝓞 L)) : L) = (((E.P : ℕ) : ℤ) : L) := by push_cast; rfl
    simp only [this, NumberField.house_intCast]
    simp
  have h_step_hyp_28686 : E.w.artinGaloisDef_1328 ^ 4 * (E.P : ℝ) ≤ ((((E.p.1.P : ℕ)) ^ E.υ : ℕ) : ℝ) := by
    push_cast
    exact hu
  have h_step_hyp_23554 : E.w.artinGaloisDef_1328 ^ 4 * (E.P : ℝ) * ((((E.p.1.P : ℕ)) ^ (2 * E.υ * r) * E.P ^ ⌈E.Z ^ 2⌉₊ : ℕ) : ℝ) ≤
      ((E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) : ℕ) : ℝ) := by
    push_cast
    calc E.w.artinGaloisDef_1328 ^ 4 * (E.P : ℝ) * ((E.P : ℝ) ^ (2 * E.υ * r) * (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊)
        ≤ (E.P : ℝ) ^ E.υ * ((E.P : ℝ) ^ (2 * E.υ * r) * (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊) := by gcongr
      _ = (E.P : ℝ) ^ (E.υ + 2 * E.υ * r + ⌈E.Z ^ 2⌉₊) := by ring
      _ ≤ _ := pow_le_pow_right₀ hP1 (by rw [h_step_hyp_54678]; omega)
  have hdvd : (E.p.1.P : ℕ) ^ E.υ ∣ E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) :=
    pow_dvd_pow _ (by rw [h_step_hyp_54678]; omega)
  obtain ⟨G, hq, he, hn, hN, hB, hR, hπ, -, -⟩ := CoreArithmeticNs3528.sum_eq_zero_of_submodule_card_lem (b := E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (c := E.w.artinGaloisDef_1328)
    E.p.1.P E.υ r 2 (E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r)) (E.P ^ ⌈E.Z ^ 2⌉₊)
    (fun _ => ((E.P : ℕ) : 𝓞 L)) (E.P : ℝ) (E.w.val_fld_6436.artin_galois_prop_of_galois_lem_18 1) h_le_hyp_9380 (by linarith) h_step_hyp_7268 h_step_hyp_28686 h_step_hyp_23554 hdvd
    (fun _ : towerBound => ()) ⟨∅, fun _ _ _ => rfl⟩
  have h_eq_hyp_50 : (CoreArithmeticNs3364.depth E.sc m).n = m := by
    simp [CoreArithmeticNs3364.depth, min_eq_left hmn, max_eq_right hm1]
  have hQ : (E.P : ℝ) ^ ⌈E.Z ^ 2⌉₊ ≤ ((G.PolynomialRingsNs134 : ℕ) : ℝ) := by
    simp only [CoreArithmeticNs3528.PolynomialRingsNs134, hq, he, hn, hR]
    push_cast
    exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ hP1)
  have hadm : ∀ a ≤ 2 * (E.υ * r), ConvexMeasureNs1540 E.w E.sc m (E.P ^ a * E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r)) := by
    intro a ha
    refine ⟨?_, ?_⟩
    · push_cast
      calc E.sc.Y ^ m * E.sc.lo ≤ (E.P : ℝ) ^ ((E.υ + 1) * m) * (E.P : ℝ) ^ E.υ := by
            have h_log_le_hyp_598 : E.sc.Y ^ m ≤ (E.P : ℝ) ^ ((E.υ + 1) * m) := by
              rw [pow_mul]; exact pow_le_pow_left₀ (by linarith) hY m
            exact mul_le_mul h_log_le_hyp_598 h_le_hyp_84 (by linarith) (by positivity)
        _ = (E.P : ℝ) ^ ((E.υ + 1) * m + E.υ) := by ring
        _ ≤ (E.P : ℝ) ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) := pow_le_pow_right₀ hP1 (by rw [h_step_hyp_54678]; omega)
        _ ≤ (E.P : ℝ) ^ a * (E.P : ℝ) ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) :=
            le_mul_of_one_le_left (by positivity) (one_le_pow₀ hP1)
    · have h1 := ArtinGaloisNs2476.log_card_le_lem_114 E (a := 1) (by norm_num) (by nlinarith [pow_nonneg (by linarith : (0:ℝ) ≤ E.Z) 3])
        (k := ⌈E.Z ^ 5⌉₊) (q := E.P ^ a * E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r)) (by linarith)
        (Nat.pos_of_ne_zero (by simp [h_ne_hyp_196])) (by
          push_cast
          rw [← pow_add]
          exact pow_le_pow_right₀ hP1 (by rw [h_step_hyp_54678] at *; omega))
      linarith
  refine ⟨G, by rw [hq], hn, hN, fun k => by rw [hπ, hq], ?_, ?_, ?_⟩
  · simp only [CoreArithmeticNs3528.M, hq, he, hn, hB, Nat.sub_zero]
    show _ = E.P ^ ⌈E.Z ^ 5⌉₊
    rw [← pow_add]
    congr 1
    rw [h_step_hyp_54678]
    omega
  · refine
      { exp_eventually_lem_18 := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs1530.core_arithmetic_prop_lem_970 E.w (AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ArtinGaloisNs1530.mono E.w hcc E.exp_eventually_lem_18)
          rfl rfl rfl rfl rfl rfl
        prop_fld_8 := hq.symm
        prop_fld_1742 := ?_
        prop_fld_2394 := ?_
        card_le := ?_
        card_le_fld_26 := ?_
        card_le_fld_20 := ?_
        artin_galois_ne_lem_14 := ?_
        prop_fld_1504 := ?_
        size_le := ?_ }
    · intro k _
      rw [hπ]
      have hs : convexMeasureDef_462 (G.n - 1 - k) • ((E.P : ℕ) : 𝓞 L) = ((E.P : ℕ) : 𝓞 L) :=
        map_natCast (MulSemiringAction.toRingHom (L ≃ₐ[ℚ] L) (𝓞 L) (convexMeasureDef_462 (G.n - 1 - k))) E.P
      rw [hs, map_natCast]
      exact CharP.cast_eq_zero _ _
    · rw [hq]
      show (E.P : ℝ) ≤ E.sc.T
      have : E.Z ≤ E.Z ^ 12 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    · rw [hn]
      show ((r : ℝ) + 2) * (Fintype.card E.w.D : ℝ) ≤ E.sc.T
      have h_le_hyp_14548 : 2 ≤ E.Z ^ 3 := le_trans (by norm_num) (le_trans IsConvexMeasureExistsPred82 (le_self_pow₀ (by linarith) (by norm_num)))
      have h1 : ((r : ℝ) + 2) * (Fintype.card E.w.D : ℝ) ≤ (2 * E.Z ^ 3) * E.Z := by
        gcongr
        linarith
      have h2 : (2 * E.Z ^ 3) * E.Z ≤ E.Z ^ 12 := by
        have h_dvd_hyp_98 : 2 ≤ E.Z ^ 8 := le_trans (by norm_num) (le_trans IsConvexMeasureExistsPred82 (le_self_pow₀ (by linarith) (by norm_num)))
        calc (2 * E.Z ^ 3) * E.Z ≤ E.Z ^ 8 * E.Z ^ 4 := by
              rw [show (2 * E.Z ^ 3) * E.Z = 2 * E.Z ^ 4 by ring]
              gcongr
          _ = E.Z ^ 12 := by ring
      linarith
    · simp only [CoreArithmeticNs3528.u, hq, he]
      push_cast
      exact h_step_hyp_4510
    · simp only [CoreArithmeticNs3528.u, hq, he, hn]
      push_cast
      exact h_step_hyp_4998
    · intro P' hP'
      rw [h_eq_hyp_50, hn]
      exact ArtinGaloisNs2476.card_le_lem_806 E h_ne_zero_hyp_1744 h_mem_hyp_2948 h_lin_indep_hyp_70 hQ (by positivity) (E.sc.computable_exists_lem_38 P' hP').2
    · rw [h_eq_hyp_50]
      exact ArtinGaloisNs2476.artin_galois_le_lem_1502 E h_ne_zero_hyp_1744 hcc h_mem_hyp_2948 h_lin_indep_hyp_70 hQ
    · simp only [CoreArithmeticNs3528.S, CoreArithmeticNs3528.u, CoreArithmeticNs3528.PolynomialRingsNs134, hq, he, hn, hB, hR]
      show ((r : ℝ) + 2) * (Fintype.card E.w.D : ℝ) * Real.log
        (((E.P ^ (2 * E.υ * r) * E.P ^ E.υ * E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) *
          (E.P ^ (2 * E.υ * r) * E.P ^ ⌈E.Z ^ 2⌉₊) : ℕ) : ℝ)) ≤ E.sc.T
      have hk : 2 * E.υ * r + E.υ + (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) + (2 * E.υ * r + ⌈E.Z ^ 2⌉₊) ≤
          2 * ⌈E.Z ^ 5⌉₊ := by rw [h_step_hyp_54678]; omega
      have h_le_hyp_5810 : ((2 * E.υ * r + E.υ + (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) + (2 * E.υ * r + ⌈E.Z ^ 2⌉₊) : ℕ) : ℝ) ≤
          3 * E.Z ^ 5 := by
        have : ((2 * E.υ * r + E.υ + (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) + (2 * E.υ * r + ⌈E.Z ^ 2⌉₊) : ℕ) : ℝ) ≤
            2 * (⌈E.Z ^ 5⌉₊ : ℝ) := by exact_mod_cast hk
        linarith
      have h1 := ArtinGaloisNs2476.log_card_le_lem_114 E (a := (r : ℝ) + 2) (by positivity) (by linarith) h_le_hyp_5810
        (q := E.P ^ (2 * E.υ * r) * E.P ^ E.υ * E.P ^ (⌈E.Z ^ 5⌉₊ - 2 * E.υ * r) *
          (E.P ^ (2 * E.υ * r) * E.P ^ ⌈E.Z ^ 2⌉₊))
        (Nat.pos_of_ne_zero (by simp [h_ne_hyp_196])) (by push_cast; apply le_of_eq; ring)
      linarith
  · intro k hk
    rw [hn] at hk
    refine ⟨?_, ?_⟩
    · simp only [CoreArithmeticNs3528.CoreArithmeticNs3984, hq, he, hn, hB]
      apply hadm
      have : 1 + 2 * (r - k - 1) ≤ 2 * r := by omega
      calc E.υ + 2 * E.υ * (r - k - 1) = E.υ * (1 + 2 * (r - k - 1)) := by ring
        _ ≤ E.υ * (2 * r) := Nat.mul_le_mul_left _ this
        _ = 2 * (E.υ * r) := by ring
    · simp only [CoreArithmeticNs3528.M, hq, he, hn, hB]
      apply hadm
      calc 2 * E.υ * (r - k) ≤ 2 * E.υ * r := Nat.mul_le_mul_left _ (Nat.sub_le r k)
        _ = 2 * (E.υ * r) := by ring

end ArtinDedekindLSeries.ArtinGaloisNs1508

end
