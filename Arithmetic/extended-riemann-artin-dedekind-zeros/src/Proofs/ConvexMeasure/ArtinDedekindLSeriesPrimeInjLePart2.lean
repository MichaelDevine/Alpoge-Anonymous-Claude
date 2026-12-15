module
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPrimeZmod10
public import Proofs.ConvexMeasure.ConvexMeasureNs570CoprimeEqPrime

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ConvexMeasureNs570

theorem prime_inj_le_lem_6 (hH : IsExpGaloisExistsPred) : ∃ c : ℕ, ∀ c' : ℕ, c ≤ c' → ∀ (w : CombinatoricsGraphNs232), IsArtinGaloisEqPred1330 w.A →
    ∀ (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422) (S z : ℝ), CoreArithmeticNs2922 c' sc g S z →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ] (N : ℕ) (a : σ → ℕ → ℝ → ℝ≥0) (q Ω : σ → ℕ)
      [∀ α, NeZero (q α)], Frame c' sc g S z N a q Ω →
    ∀ (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) (ch : Finset σ) (q' CoreArithmeticNs3504 : σ → ℕ) [∀ α, NeZero (q' α)]
      [∀ α, NeZero (CoreArithmeticNs3504 α)] (m : ℕ) (Q : Fin m → Nat.Primes) (A : Fin m → Finset σ), Function.Injective Q →
      (∀ j, sc.T / 4 ≤ (Q j : ℝ) ∧ (Q j : ℝ) ≤ sc.T) → (∀ j, A j ⊆ ch) → (∀ α ∈ ch, CoreArithmeticNs3504 α = primeProdPrimeDef_2 Q A α) →
      (∀ α ∈ ch, (CoreArithmeticNs3504 α : ℝ) * q' α * (g.β * sc.T) ^ (2 * c') ≤ q α) →
    ∀ (X₁ : ∀ k : σ × Fin N, towerBound → ZMod (q k.1)) (E : ∀ k : σ × Fin N, towerBound → ZMod (CoreArithmeticNs3504 k.1))
      (X' : ∀ k : σ × Fin N, towerBound → ZMod (q' k.1)), MatrixLinearNs1134 (fun ω k => (X₁ k ω, E k ω, X' k ω)) →
    ∀ j, w.IsZmodPrimeEqPred (Q j) (w.zmodDef_132 N J (zmodZmodDef_180 ch X₁ E X'))
        (w.primeZmodDef_10 (expDef_66 sc g) Ω (Q j) (A j) X₁ E) - ((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2) ≤
      w.IsZmodPrimeEqPred (Q j) (w.zmodDef_132 N J (zmodZmodDef_180 ch X₁ E X')) ((expDef_66 sc g).toNNReal • w.zmodDef_34 ch X₁ E) := by
  refine ⟨6, ?_⟩
  intro c' hc' w hI sc g S z hM σ _ _ N a q Ω _ hF J ch q' CoreArithmeticNs3504 _ _ m Q A hQ h_step_hyp_55370 hA h_le_hyp_12796 h_dvd_hyp_224 X₁ E X' hU j
  classical
  obtain ⟨hY, h_mem_hyp_1758, h_val_hyp_196⟩ := convex_measure_eq_of_zmod_lem_488 hU
  set cc : ℝ≥0 := (expDef_66 sc g).toNNReal with hcc
  let U : ∀ k : σ × Fin N, towerBound → ZMod (Q j : ℕ) × ℕ := fun k ω =>
    if k.1 ∈ A j then ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1) else (0, 0)
  let R : ∀ k : σ × Fin N, towerBound → ℕ × ℕ := fun k ω =>
    if k.1 ∈ A j then ((X₁ k ω).val % Ω k.1, ((X₁ k ω).val + (E k ω).val) % (CoreArithmeticNs3504 k.1 / Q j))
    else if k.1 ∈ ch then ((X₁ k ω).val, (E k ω).val) else (0, 0)
  have hUY : ∀ k, IsConvexMeasureEqPred184 (U k) (mvpoly_poly_eq_lem_28 (X₁ k) (mvpoly_poly_eq_lem_28 (E k) (X' k))) := fun k ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    simp only [U, h.1, h.2.1]
  have h_step_hyp_4348 : ∀ k, IsConvexMeasureEqPred184 (R k) (mvpoly_poly_eq_lem_28 (X₁ k) (mvpoly_poly_eq_lem_28 (E k) (X' k))) := fun k ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    simp only [R, h.1, h.2.1]
  have h_step_hyp_49020 : ∀ k, IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 (X₁ k) (E k)) (mvpoly_poly_eq_lem_28 (X₁ k) (mvpoly_poly_eq_lem_28 (E k) (X' k))) := fun k ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
    exact ⟨h.1, h.2.1⟩
  have h_step_hyp_61630 : CombinatoricsGraphNs454 U := core_arithmetic_prop_lem_3990 hY hUY
  have h_integrable_hyp_56 : CombinatoricsGraphNs454 R := core_arithmetic_prop_lem_3990 hY h_step_hyp_4348
  have h_integrable_hyp_114 : CombinatoricsGraphNs454 fun k => mvpoly_poly_eq_lem_28 (U k) (R k) := core_arithmetic_prop_lem_3990 hY fun k => core_arithmetic_eq_lem_21136 (hUY k) (h_step_hyp_4348 k)
  have hPi : CombinatoricsGraphNs454 fun k => mvpoly_poly_eq_lem_28 (X₁ k) (E k) := core_arithmetic_prop_lem_3990 hY h_step_hyp_49020
  have h_le_hyp_1588 : ∀ k, Loc (mvpoly_poly_eq_lem_28 (X₁ k) (mvpoly_poly_eq_lem_28 (E k) (X' k))) := fun k => (h_mem_hyp_1758 k).1
  have h_log_le_hyp_854 : ∀ k, Loc (U k) := fun k => (h_le_hyp_1588 k).convex_measure_eq_lem_7476 (hUY k)
  have h_step_hyp_27298 : ∀ k, Loc (R k) := fun k => (h_le_hyp_1588 k).convex_measure_eq_lem_7476 (h_step_hyp_4348 k)
  have hPl : ∀ k, Loc (mvpoly_poly_eq_lem_28 (X₁ k) (E k)) := fun k => (h_le_hyp_1588 k).convex_measure_eq_lem_7476 (h_step_hyp_49020 k)
  have hsplit : ∀ k : σ × Fin N, k.1 ∈ A j → NeZero (CoreArithmeticNs3504 k.1 / Q j) ∧
      Indep (U k) (R k) ∧ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (X₁ k) (E k)) =
        IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (U k) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (R k) := by
    intro k hk
    have hch := hA j hk
    have hs := coprime_eq_of_prime_inj_lem hQ A hk
    rw [← h_le_hyp_12796 k.1 hch] at hs
    have hD : NeZero (CoreArithmeticNs3504 k.1 / Q j) := ⟨fun h0 => by
      rw [h0, mul_zero] at hs; exact NeZero.ne (CoreArithmeticNs3504 k.1) hs.1.symm⟩
    have : NeZero (Q j : ℕ) := ⟨(Q j).2.ne_zero⟩
    have h_step_hyp_61992 : 0 < Ω k.1 := Nat.pos_of_ne_zero fun h0 => by
      have hd := hF.prop_fld_1414 k.1
      rw [h0, zero_dvd_iff] at hd
      exact NeZero.ne (q k.1) hd
    obtain ⟨hi, hf⟩ := zmod_eq_of_coprime_lem_2 (h_val_hyp_196 k) (Q j) (CoreArithmeticNs3504 k.1 / Q j) (Ω k.1) h_step_hyp_61992 (hF.prop_fld_1414 k.1) hs.1 hs.2
    have combinatoricsGraphDef_120 : U k = fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1) :=
      funext fun ω => by simp [U, hk]
    have coreArithmeticDef_1016 : R k = fun ω => ((X₁ k ω).val % Ω k.1, ((X₁ k ω).val + (E k ω).val) % (CoreArithmeticNs3504 k.1 / Q j)) :=
      funext fun ω => by simp [R, hk]
    refine ⟨hD, by rw [combinatoricsGraphDef_120, coreArithmeticDef_1016]; exact hi, ?_⟩
    rw [combinatoricsGraphDef_120, coreArithmeticDef_1016, ← (convex_measure_eq_zero_lem_1022 hi).1]
    refine convex_measure_eq_lem_5488 hf fun ω ω' h => ?_
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h ⊢
    simp [h.1, h.2]
  have h_ideal_hyp_70 : ∀ k, Indep (U k) (R k) := by
    intro k
    by_cases hk : k.1 ∈ A j
    · exact (hsplit k hk).2.1
    · have combinatoricsGraphDef_120 : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, hk]
      rw [combinatoricsGraphDef_120]
      exact convex_measure_eq_lem_6748 _ (h_step_hyp_27298 k)
  have h_step_hyp_26658 : Indep (fun ω k => U k ω) (fun ω k => R k ω) := convex_measure_eq_lem_3328 h_integrable_hyp_114 h_step_hyp_61630 h_integrable_hyp_56 h_ideal_hyp_70
  have h_step_hyp_49442 : ∀ k : σ × Fin N, k.1 ∈ ch → IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (X₁ k) (E k)) =
      IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (U k) ⊞₂ IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (R k) := by
    intro k hk
    by_cases h_step_hyp_62032 : k.1 ∈ A j
    · exact (hsplit k h_step_hyp_62032).2.2
    · have combinatoricsGraphDef_120 : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, h_step_hyp_62032]
      have coreArithmeticDef_1016 : R k = fun ω => ((X₁ k ω).val, (E k ω).val) := by
        funext ω; simp [R, h_step_hyp_62032, hk]
      rw [combinatoricsGraphDef_120, convex_measure_eq_zero_lem_312, convex_measure_eq_lem_2438, coreArithmeticDef_1016]
      refine convex_measure_eq_lem_5488 (fun ω ω' h => ?_) fun ω ω' h => ?_
      · simp only [Prod.mk.injEq] at h
        simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]
        exact ⟨ZMod.val_injective _ h.1, ZMod.val_injective _ h.2⟩
      · simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
        simp [h.1, h.2]
  have h_step_hyp_60468 : ∀ (k : σ × Fin N) {Γ : Type} (V : towerBound → Γ), Loc V → IsConvexMeasureEqPred184 V (mvpoly_poly_eq_lem_28 (X₁ k) (mvpoly_poly_eq_lem_28 (E k) (X' k))) →
      ∀ c : ℝ≥0, (c • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V).integrable_integral_eq_of_tendsto_lem = 0 ∧
        ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (X₁ k) (mvpoly_poly_eq_lem_28 (E k) (X' k))) (c • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 V) := fun k Γ V hV h_le_hyp_1582 c =>
    ⟨by rw [FilteredRingGrading.integral_le_lem_12, (convex_measure_eq_lem_3042 hV).integrable_integral_eq_of_tendsto_lem, mul_zero],
      (closed_abs_eq_lem_2 _).1.smul _ _ ((convex_measure_eq_lem_6708 hV).mono h_le_hyp_1582)⟩
  have hcell : cc • w.zmodDef_34 ch X₁ E = core_arithmetic_prop_lem_1546 Finset.univ (fun k => cc • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (U k)) ⊞₂
      core_arithmetic_prop_lem_1546 Finset.univ (fun k => cc • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (R k)) := by
    obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 (W := w.A.toConvexMeasureNs210) hPi
      (x := fun k => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (mvpoly_poly_eq_lem_28 (X₁ k) (E k))) fun k => ⟨convex_measure_eq_lem_3042 (hPl k), convex_measure_eq_lem_6708 (hPl k)⟩
    unfold CombinatoricsGraphNs232.zmodDef_34
    rw [AnalyticZeroFree.convex_measure_eq_lem_336, convex_measure_eq_lem_3712 h_step_hyp_13302 (fun k : σ × Fin N => k.1 ∈ ch) fun k _ => h_step_hyp_13302.smul _ _ (hmem k),
      (IsMvpolyPolyEqPred34 hY (fun k => h_step_hyp_60468 k _ (h_log_le_hyp_854 k) (hUY k) cc) fun k => h_step_hyp_60468 k _ (h_step_hyp_27298 k) (h_step_hyp_4348 k) cc).1]
    refine convex_measure_eq_lem_5068 fun k _ => ?_
    split_ifs with hk
    · rw [h_step_hyp_49442 k hk, convex_measure_eq_lem_5054]
    · have h_step_hyp_62032 : k.1 ∉ A j := fun h => hk (hA j h)
      have combinatoricsGraphDef_120 : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, h_step_hyp_62032]
      have coreArithmeticDef_1016 : R k = fun _ => ((0 : ℕ), (0 : ℕ)) := funext fun ω => by simp [R, h_step_hyp_62032, hk]
      rw [combinatoricsGraphDef_120, coreArithmeticDef_1016, convex_measure_eq_zero_lem_312, convex_measure_eq_zero_lem_312, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2, convex_measure_eq_lem_2438]
  have h_eq_hyp_1274 : w.primeZmodDef_10 (expDef_66 sc g) Ω (Q j) (A j) X₁ E =
      core_arithmetic_prop_lem_1546 Finset.univ (fun k => cc • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (U k)) := by
    obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 (W := w.A.toConvexMeasureNs210) h_step_hyp_61630
      (x := fun k => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (U k)) fun k => ⟨convex_measure_eq_lem_3042 (h_log_le_hyp_854 k), convex_measure_eq_lem_6708 (h_log_le_hyp_854 k)⟩
    have combinatoricsGraphDef_120 : ∀ k : σ × Fin N, k.1 ∈ A j → U k =
        fun ω => ((((X₁ k ω).val + (E k ω).val : ℕ) : ZMod (Q j : ℕ)), (X₁ k ω).val / Ω k.1) :=
      fun k hk => funext fun ω => by simp [U, hk]
    unfold CombinatoricsGraphNs232.primeZmodDef_10
    rw [convex_measure_eq_lem_3712 h_step_hyp_13302 (fun k : σ × Fin N => k.1 ∈ A j) fun k hk => by
      rw [← combinatoricsGraphDef_120 k hk]; exact h_step_hyp_13302.smul _ _ (hmem k)]
    refine convex_measure_eq_lem_5068 fun k _ => ?_
    split_ifs with hk
    · rw [← combinatoricsGraphDef_120 k hk]
    · have e0 : U k = fun _ => ((0 : ZMod (Q j : ℕ)), (0 : ℕ)) := funext fun ω => by simp [U, hk]
      rw [e0, convex_measure_eq_zero_lem_312, CoreArithmeticNs3666.convex_measure_eq_zero_lem_2]
  rw [convex_measure_eq_lem_562 _ h_step_hyp_61630 h_log_le_hyp_854, convex_measure_eq_lem_562 _ h_integrable_hyp_56 h_step_hyp_27298] at hcell
  rw [convex_measure_eq_lem_562 _ h_step_hyp_61630 h_log_le_hyp_854] at h_eq_hyp_1274
  have h_det_hyp_82 : ∀ k, MatrixLinearNs1134 (zmodZmodDef_180 ch X₁ E X' k) := by
    intro k
    by_cases hk : k.1 ∈ ch
    · have h := MatrixLinearNs1134.matrix_linear_eq_lem_2346 (h_mem_hyp_1758 k) fun p : ZMod (CoreArithmeticNs3504 k.1) × ZMod (q' k.1) =>
        ((p.1.val : ZMod (q k.1)) + ((CoreArithmeticNs3504 k.1 * p.2.val : ℕ) : ZMod (q k.1)))
      have e : zmodZmodDef_180 ch X₁ E X' k = fun ω => X₁ k ω +
          (((E k ω).val : ZMod (q k.1)) + ((CoreArithmeticNs3504 k.1 * (X' k ω).val : ℕ) : ZMod (q k.1))) :=
        funext fun ω => by simp [zmodZmodDef_180, hk, add_assoc]
      rw [e]
      exact (convex_measure_iff_lem_102.1 h).1
    · have e : zmodZmodDef_180 ch X₁ E X' k = X₁ k := funext fun ω => by simp [zmodZmodDef_180, hk]
      rw [e]
      exact (convex_measure_iff_lem_102.1 (h_mem_hyp_1758 k)).1
  have hXY : ∀ k, IsConvexMeasureEqPred184 (zmodZmodDef_180 ch X₁ E X' k) (mvpoly_poly_eq_lem_28 (X₁ k) (mvpoly_poly_eq_lem_28 (E k) (X' k))) := fun k ω ω' h => by
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    simp only [zmodZmodDef_180, h.1, h.2.1, h.2.2]
  set y := w.zmodDef_132 N J (zmodZmodDef_180 ch X₁ E X') with hy
  have hy0 : y.integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [hy, CombinatoricsGraphNs232.zmodDef_132, CombinatoricsGraphNs232.IsZmodEqPred2]
    exact w.convex_measure_eq_zero_lem_772 _ _ fun k _ => (J k.1).mean _ (h_det_hyp_82 k)
  have val_fld_2864 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have h_mem_hyp_3552 : 1 ≤ g.β * sc.T := by
    have hb : sc.T ^ c' ≤ g.β := hM.exp_eventually_lem_18.2.2.2.1
    have h1 : 1 ≤ sc.T ^ c' := one_le_pow₀ (by linarith)
    nlinarith
  have hS1 : (1 : ℝ) ≤ S := by linarith [hM.prop_fld_696, hM.core_arithmetic_le_lem_4808]
  have hST : S ≤ sc.T := (le_self_pow₀ hS1 (by omega)).trans hM.prop_fld_548
  have h_eq_hyp_3140 : 2 * z ≤ sc.T := by
    have h1 : S ^ 2 ≤ S ^ c' := pow_le_pow_right₀ hS1 (by omega)
    nlinarith [hM.core_arithmetic_le_lem_4808, hM.prop_fld_696, hM.prop_fld_548]
  have h_mem_hyp_4030 : ∀ k : σ × Fin N, k.1 ∈ ch → H (R k) ≤ sc.T := by
    intro k hk
    have h_step_hyp_37434 : IsConvexMeasureEqPred184 (R k) (mvpoly_poly_eq_lem_28 (X₁ k) (E k)) := fun ω ω' h => by
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
      simp only [R, h.1, h.2]
    have h_le_hyp_6428 : (CoreArithmeticNs3504 k.1 : ℝ) ≤ q k.1 := by
      have h1 : (1 : ℝ) ≤ q' k.1 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne _)
      have h2 : (1 : ℝ) ≤ (g.β * sc.T) ^ (2 * c') := one_le_pow₀ h_mem_hyp_3552
      have h3 := h_dvd_hyp_224 k.1 hk
      have h0 : (0 : ℝ) ≤ CoreArithmeticNs3504 k.1 := Nat.cast_nonneg _
      calc (CoreArithmeticNs3504 k.1 : ℝ) = CoreArithmeticNs3504 k.1 * 1 * 1 := by ring
        _ ≤ CoreArithmeticNs3504 k.1 * q' k.1 * (g.β * sc.T) ^ (2      * c') :=
          mul_le_mul (mul_le_mul_of_nonneg_left           h1 h0) h2 zero_le_one (by positivity)
        _ ≤ q k.1 := h3
    have polynomial_rings_eq_lem_1442 : (0 : ℝ) < q k.1 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    have core_arithmetic_le_lem_1142 : (0 : ℝ) < CoreArithmeticNs3504 k.1 := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne _)
    calc H (R k) ≤ H (mvpoly_poly_eq_lem_28 (X₁ k) (E k)) := log_card_sum_le_lem_82 (hPl k) h_step_hyp_37434
      _ ≤ Real.log (Fintype.card (ZMod (q k.1) × ZMod (CoreArithmeticNs3504 k.1))) := log_card_sum_le_lem_20 (hPl k)
      _ = Real.log (q k.1) + Real.log (CoreArithmeticNs3504 k.1) := by
          rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul, Real.log_mul polynomial_rings_eq_lem_1442.ne' core_arithmetic_le_lem_1142.ne']
      _ ≤ z + z := add_le_add (hF.log_le_fld_12 k.1) ((Real.log_le_log core_arithmetic_le_lem_1142 h_le_hyp_6428).trans (hF.log_le_fld_12 k.1))
      _ ≤ sc.T := by linarith
  have hip : -((((Fintype.card σ * N : ℕ) : ℝ)) * (100 * sc.e * sc.T)) ≤
      tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω k => R k ω) := by
    have e1 : IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω k => R k ω) =
        core_arithmetic_prop_lem_1546 Finset.univ (fun k => (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (R k)) := by
      rw [convex_measure_eq_lem_562 _ h_integrable_hyp_56 h_step_hyp_27298, one_smul]
    have matrix_eq_zero_lem_168 : ∀ k : σ × Fin N, ((J k.1).Y (zmodZmodDef_180 ch X₁ E X' k)).integrable_integral_eq_of_tendsto_lem = 0 ∧
        ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 (X₁ k) (mvpoly_poly_eq_lem_28 (E k) (X' k))) ((J k.1).Y (zmodZmodDef_180 ch X₁ E X' k)) := fun k =>
      ⟨(J k.1).mean _ (h_det_hyp_82 k), ((J k.1).fix _ (h_det_hyp_82 k)).mono (hXY k)⟩
    rw [hy, e1, CombinatoricsGraphNs232.zmodDef_132, CombinatoricsGraphNs232.IsZmodEqPred2, (IsMvpolyPolyEqPred34 hY matrix_eq_zero_lem_168 fun k => h_step_hyp_60468 k _ (h_step_hyp_27298 k) (h_step_hyp_4348 k) 1).2.2]
    have hc : ((Fintype.card σ * N : ℕ) : ℝ) = ∑ _k : σ × Fin N, (1 : ℝ) := by
      simp [Fintype.card_prod, Fintype.card_fin]
    rw [hc, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [one_smul, one_mul]
    by_cases hk : k.1 ∈ ch
    · exact CombinatoricsGraphNs232.ConvexMeasureNs1206.convex_measure_le_of_zmod_lem_148 w (J k.1) (h_det_hyp_82 k) (h_step_hyp_27298 k) (h_mem_hyp_4030 k hk)
    · have h_step_hyp_62032 : k.1 ∉ A j := fun h => hk (hA j h)
      have coreArithmeticDef_1016 : R k = fun _ => ((0 : ℕ), (0 : ℕ)) := funext fun ω => by simp [R, h_step_hyp_62032, hk]
      rw [coreArithmeticDef_1016, convex_measure_eq_zero_lem_312, convex_measure_eq_zero_lem_128]
      have := sc.polynomial_rings_lt_lem_40
      nlinarith
  have matrix_linear_exists_lem_1318 : 0 ≤ expDef_66 sc g := by
    unfold expDef_66
    have := g.val_fld_5168
    positivity
  have ht : expDef_66 sc g ≤ 2 * z * g.β := by
    unfold expDef_66
    have h1 : (sc.n : ℝ) * g.β ≤ z * g.β := mul_le_mul_of_nonneg_right hM.inj_le_lem_42 g.val_fld_5168.le
    have h2 := hM.exp_le_of_log_lem_10
    have h3 : (0 : ℝ) ≤ sc.n * g.β := by have := g.val_fld_5168; positivity
    calc (sc.n : ℝ) * g.β * Real.exp (g.K * g.η) ≤ z * g.β * 2 :=
          mul_le_mul h1 h2 (Real.exp_pos _).le (by nlinarith [hM.prop_fld_696, g.val_fld_5168])
      _ = 2 * z * g.β := by ring
  have he : sc.e * sc.T ^ 6 ≤ 1 := by
    have h_mem_hyp_1064 : 0 < sc.T ^ c' := by positivity
    have h1 : sc.T ^ 6 ≤ sc.T ^ c' := pow_le_pow_right₀ (by linarith) hc'
    have h2 : sc.e * sc.T ^ c' ≤ 1 := by
      have := mul_le_mul_of_nonneg_right hM.exp_eventually_lem_18.1.1 h_mem_hyp_1064.le
      rwa [inv_mul_cancel₀ h_mem_hyp_1064.ne'] at this
    have := sc.polynomial_rings_lt_lem_40
    nlinarith
  have hnum := convex_measure_le_lem_3334 val_fld_2864 (hM.prop_fld_696.trans hM.core_arithmetic_le_lem_4808) hM.core_arithmetic_le_lem_4808 hST sc.polynomial_rings_lt_lem_40.le he g.val_fld_5168.le ht
    (Nat.cast_nonneg (Fintype.card σ * N))
  have h_step_hyp_21332 : Loc fun ω k => U k ω := convex_measure_eq_zero_lem_358 h_log_le_hyp_854
  have h_step_hyp_59894 : ConvexMeasureConeNs2 (fun ω k => U k ω) (cc • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω k => U k ω) :=
    (closed_abs_eq_lem_2 _).1.smul _ _ (convex_measure_eq_lem_6708 h_step_hyp_21332)
  have hx0 : (cc • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω k => U k ω).integrable_integral_eq_of_tendsto_lem = 0 := by
    rw [FilteredRingGrading.integral_le_lem_12, (convex_measure_eq_lem_3042 h_step_hyp_21332).integrable_integral_eq_of_tendsto_lem, mul_zero]
  have key := convex_measure_le_of_prime_lem_28 hI (Q j) h_step_hyp_26658.symm h_step_hyp_59894 hx0 hy0 cc
  have h_eq_hyp_7934 : (cc : ℝ) = expDef_66 sc g := Real.coe_toNNReal _ matrix_linear_exists_lem_1318
  have polynomial_rings_le_of_mvpoly_poly_lem_152 : -(((Fintype.card σ * N : ℕ) : ℝ) * g.β / (2 * S ^ 2)) ≤
      cc * tensorLiouvilleDef_126 y (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun ω k => R k ω) := by
    rw [h_eq_hyp_7934]
    have := mul_le_mul_of_nonneg_left hip matrix_linear_exists_lem_1318
    nlinarith
  unfold CombinatoricsGraphNs232.IsZmodPrimeEqPred
  rw [h_eq_hyp_1274, hcell]
  linarith

end ArtinDedekindLSeries
