module

public import Proofs.CoreArithmetic.CoreArithmeticNs810SumLeFin
public import Proofs.ConvexMeasure.PolynomialRingsNs34ConvexMeasureEqPart4
public import Proofs.ConvexMeasure.ConvexMeasureNs1482Zmod336
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeConvexMeasureEq
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1918

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs810

private theorem convex_measure_eq_lem_936 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ ι : Type} [Fintype Γ] [Fintype ι] (F : ι → ConvexMeasureNs1988 w Γ)
    (X : towerBound → Γ) : (sum_le_of_fin_place_lem_28 F).Y X = core_arithmetic_prop_lem_1546 Finset.univ fun i => (F i).Y X := by
  unfold sum_le_of_fin_place_lem_28 core_arithmetic_prop_lem_1546
  generalize (Finset.univ : Finset ι).toList = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact congrArg (fun t => (F a).Y X ⊞₂ t) ih

private theorem convex_measure_mem_lem_154 {X' : Type} [MetricSpace X'] [CoreArithmeticNs3666 X'] [CoreArithmeticNs176 X'] {𝒦 : Set X'}
    (h : CoreArithmeticNs488 𝒦) {ι : Type} (s : Finset ι) {u : ι → X'} (hu : ∀ i, u i ∈ 𝒦) : core_arithmetic_prop_lem_1546 s u ∈ 𝒦 := by
  unfold core_arithmetic_prop_lem_1546
  generalize s.toList = l
  induction l with
  | nil => exact h.zero
  | cons a l ih =>
    simp only [List.map_cons, List.foldr_cons]
    exact h.box _ (hu a) _ ih

private theorem sum_mem_lem_1352 {X' : Type} [MetricSpace X'] [CoreArithmeticNs3666 X'] [CoreArithmeticNs176 X'] {𝒦 : Set X'}
    (h : CoreArithmeticNs488 𝒦) {ι : Type} (s : Finset ι) {z : X'} (hz : z ∈ 𝒦) {u : ι → X'}
    (hu : ∀ i, u i ∈ 𝒦) : tensorLiouvilleDef_126 z (core_arithmetic_prop_lem_1546 s u) = ∑ i ∈ s, tensorLiouvilleDef_126 z (u i) := by
  have e1 : core_arithmetic_prop_lem_1546 ({()} : Finset Unit) (fun _ => z) = z := by simp [core_arithmetic_prop_lem_1546]
  have := h.sum_mem_lem_946 (s := ({()} : Finset Unit)) (u := fun _ => z) (fun _ _ => hz)
    (fun i _ => hu i) (t := s)
  rw [e1] at this
  simpa using this


theorem convex_measure_eq_of_card_lem_8 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl] [Fintype h_step_hyp_49496] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ)
    {Q : σ → ℕ} [∀ α, NeZero (Q α)] [∀ α, NeZero (e.matrix_linear_prop_lem_860 1 Q α)] (ha : e.MatrixLinearNs364 1 Q) (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc)
    (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.ConvexMeasureNs1206 sc (e.matrix_linear_prop_lem_860 1 Q α) (st' α)) (h_step_hyp_48312 : ∀ π, w.ConvexMeasureNs1206 sc (Q (e.lo π)) (st' (e.lo π)))
    (X : towerBound → Box (e.matrix_linear_prop_lem_860 1 Q)) (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem ((zmodDef_262 e ha (fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun π => (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X) ≤
      Real.sqrt (∑ α, sumIntegralDef sc.n (st' α) (st' α)) + Fintype.card σ * ConvexMeasureNs1482.tendstoDef sc 1 := by
  classical
  have h_card_eq_hyp_30 := (convex_measure_iff_lem_316 (E := fun α ω => X ω α)).1 hX
  have h_log_le_hyp_854 : ∀ π, MatrixLinearNs1134 fun o => zmodDef_90 e (Q := Q) 1 π (X o) :=
    fun π => convex_measure_eq_lem_5558 (core_arithmetic_prop_lem_2238 e ha π) X hX
  obtain ⟨U, prop_fld_1338⟩ : ∃ U : Pl → w.A.M.F,
      U = fun π => (J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => proj (e.up π) (X o)) := ⟨_, rfl⟩
  obtain ⟨L, h_eq_hyp_5348⟩ : ∃ L : Pl → w.A.M.F,
      L = fun π => (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => zmodDef_90 e 1 π (X o)) := ⟨_, rfl⟩
  obtain ⟨I, hId⟩ : ∃ I : h_step_hyp_49496 → w.A.M.F,
      I = fun i => (J' (e (Sum.inr i))).toArtinGaloisNs814.toConvexMeasureNs1988.Y (fun o => proj (e (Sum.inr i)) (X o)) :=
    ⟨_, rfl⟩
  obtain ⟨pc, hpc⟩ : ∃ pc : (Pl × Fin 2) ⊕ h_step_hyp_49496 → w.A.M.F,
      pc = Sum.elim (fun p => ![U p.1, L p.1] p.2) I := ⟨_, rfl⟩
  obtain ⟨x, hxd⟩ : ∃ x : σ → w.A.M.F, x = fun α => pc (e.symm α) := ⟨_, rfl⟩
  have hxe : ∀ k, x (e k) = pc k := fun k => by simp [hxd]
  have h_step_hyp_2004 : ∀ α, (x α).integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 (fun ω => X ω α) (x α) ∧
      norm_integral_eq_of_measurable_lem (x α) ^ 2 ≤ sumIntegralDef sc.n (st' α) (st' α) + 100 * sc.e * sc.T := by
    intro α
    obtain ⟨k, rfl⟩ := e.surjective α
    rw [hxe, hpc]
    rcases k with ⟨π, j⟩ | i
    · fin_cases j
      · have hu := h_card_eq_hyp_30.1 (e (Sum.inl (π, 0)))
        simp only [Sum.elim_inl, Fin.zero_eta, Matrix.cons_val_zero, prop_fld_1338]
        refine ⟨(J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.mean _ hu, (J' (e.up π)).toArtinGaloisNs814.toConvexMeasureNs1988.fix _ hu, ?_⟩
        exact sub_le_iff_le_add'.1 (abs_le.1 ((J' (e.up π)).abs_le_of_zmod_lem w hu)).2
      · have hu := h_log_le_hyp_854 π
        simp only [Sum.elim_inl, Fin.mk_one, Matrix.cons_val_one, h_eq_hyp_5348]
        refine ⟨(h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988.mean _ hu, ?_, ?_⟩
        · refine ConvexMeasureConeNs2.mono ((h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988.fix _ hu) ?_
          intro ω ω' h
          simp only [zmodDef_90, CombinatoricsGraphPairNs.convexMeasureDef_160, Nat.mod_one, add_zero, one_mul]
          exact congrArg (fun t : ZMod (e.matrix_linear_prop_lem_860 1 Q (e.lo π)) => ((t.val : ℕ) : ZMod (Q (e.lo π)))) h
        · exact sub_le_iff_le_add'.1 (abs_le.1 ((h_step_hyp_48312 π).abs_le_of_zmod_lem w hu)).2
    · have hu := h_card_eq_hyp_30.1 (e (Sum.inr i))
      simp only [Sum.elim_inr, hId]
      refine ⟨(J' (e (Sum.inr i))).toArtinGaloisNs814.toConvexMeasureNs1988.mean _ hu,
        (J' (e (Sum.inr i))).toArtinGaloisNs814.toConvexMeasureNs1988.fix _ hu, ?_⟩
      exact sub_le_iff_le_add'.1 (abs_le.1 ((J' (e (Sum.inr i))).abs_le_of_zmod_lem w hu)).2
  obtain ⟨𝒦, h_step_hyp_13302, hmem, -⟩ := convex_measure_mem_lem_294 h_card_eq_hyp_30.2 (fun α => ⟨convex_measure_eq_lem_3976 (h_step_hyp_2004 α).1, (h_step_hyp_2004 α).2.1⟩)
  have artin_galois_eq_lem_782 : ∀ k, pc k ∈ 𝒦 := fun k => hxe k ▸ hmem (e k)
  have h_step_hyp_16730 : ∀ π, U π ∈ 𝒦 := fun π => by simpa [hpc] using artin_galois_eq_lem_782 (Sum.inl (π, 0))
  have h_log_supp_eq_hyp : ∀ π, L π ∈ 𝒦 := fun π => by simpa [hpc] using artin_galois_eq_lem_782 (Sum.inl (π, 1))
  have hIm : ∀ i, I i ∈ 𝒦 := fun i => by simpa [hpc] using artin_galois_eq_lem_782 (Sum.inr i)
  have hf : (zmodDef_262 e ha (fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun π => (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988)).Y X =
      core_arithmetic_prop_lem_1546 Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ I := by
    show (sum_le_of_fin_place_lem_28 _).Y X ⊞₂ (sum_le_of_fin_place_lem_28 _).Y X = _
    rw [convex_measure_eq_lem_936, convex_measure_eq_lem_936, prop_fld_1338, h_eq_hyp_5348, hId]
    rfl
  have h_mem_hyp_2932 : ∀ π, U π ⊞₂ L π ∈ 𝒦 := fun π => h_step_hyp_13302.box _ (h_step_hyp_16730 π) _ (h_log_supp_eq_hyp π)
  have hfm : core_arithmetic_prop_lem_1546 Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ I ∈ 𝒦 :=
    h_step_hyp_13302.box _ (convex_measure_mem_lem_154 h_step_hyp_13302 _ h_mem_hyp_2932) _ (convex_measure_mem_lem_154 h_step_hyp_13302 _ hIm)
  have hfx : core_arithmetic_prop_lem_1546 Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ I = core_arithmetic_prop_lem_1546 Finset.univ x := by
    have h1 := h_step_hyp_13302.core_arithmetic_eq_of_sum_lem_12 (s := ({()} : Finset Unit))
      (u := fun _ => core_arithmetic_prop_lem_1546 Finset.univ (fun π => U π ⊞₂ L π) ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ I)
      (t := Finset.univ) (v := x) (fun _ _ => hfm) (fun α _ => hmem α) ?_
    · simpa [core_arithmetic_prop_lem_1546] using h1
    intro z hz
    rw [Finset.sum_singleton, h_step_hyp_13302.add _ (convex_measure_mem_lem_154 h_step_hyp_13302 _ h_mem_hyp_2932) _ (convex_measure_mem_lem_154 h_step_hyp_13302 _ hIm) z hz,
      sum_mem_lem_1352 h_step_hyp_13302 _ hz h_mem_hyp_2932, sum_mem_lem_1352 h_step_hyp_13302 _ hz hIm,
      ← e.sum_comp (fun α => tensorLiouvilleDef_126 z (x α))]
    simp only [hxe, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_two, hpc, Sum.elim_inl,
      Sum.elim_inr, Matrix.cons_val_zero, Matrix.cons_val_one]
    congr 1
    exact Finset.sum_congr rfl fun π _ => h_step_hyp_13302.add _ (h_step_hyp_16730 π) _ (h_log_supp_eq_hyp π) z hz
  have hreg := IsMvpolyPolyEqPred34 h_card_eq_hyp_30.2 (x := x) (y := x) (fun α => ⟨(h_step_hyp_2004 α).1, (h_step_hyp_2004 α).2.1⟩)
    (fun α => ⟨(h_step_hyp_2004 α).1, (h_step_hyp_2004 α).2.1⟩)
  rw [hf, hfx]
  set G := ∑ α, sumIntegralDef sc.n (st' α) (st' α) with hG
  set c : ℝ := (Fintype.card σ : ℝ) with hc
  obtain ⟨-, -, h_ideal_eq_hyp_18⟩ := hT
  have h_le_hyp_11280 : (100 : ℝ) ≤ sc.T := sc.artin_galois_le_lem_1846
  have val_fld_2864 : 0 < sc.T := by linarith
  have he0 : 0 ≤ sc.e := sc.polynomial_rings_lt_lem_40.le
  have hsq : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ x) ^ 2 ≤ G + c * (100 * sc.e * sc.T) := by
    rw [hreg.2.1, hG, hc]
    refine (Finset.sum_le_sum fun α _ => (h_step_hyp_2004 α).2.2).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_ne_zero_hyp_1506 : 0 ≤ G := by
    refine Finset.sum_nonneg fun α _ => Finset.sum_nonneg fun m _ => ?_
    refine MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun μ hμ => ?_
    exact div_nonneg (mul_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _)) (le_of_lt hμ)
  have h_lt_hyp_302 : ConvexMeasureNs1482.tendstoDef sc 1 ^ 2 = sc.T ^ (-(2 / 3 : ℝ)) := by
    unfold ConvexMeasureNs1482.tendstoDef
    rw [← Real.rpow_natCast, ← Real.rpow_mul val_fld_2864.le]
    norm_num
  have hE : 100 * sc.e * sc.T ≤ ConvexMeasureNs1482.tendstoDef sc 1 ^ 2 := by
    rw [h_lt_hyp_302]
    have h1 : 100 * sc.e * sc.T ≤ 100 * sc.T ^ (-19 : ℝ) := by
      have h2 : sc.T ^ (-19 : ℝ) = sc.T ^ (-20 : ℝ) * sc.T := by
        rw [show (-19 : ℝ) = -20 + 1 by norm_num, Real.rpow_add val_fld_2864, Real.rpow_one]
      rw [h2]
      have := mul_le_mul_of_nonneg_right h_ideal_eq_hyp_18 val_fld_2864.le
      nlinarith
    have h3 : sc.T ^ (-(2 / 3 : ℝ)) = sc.T ^ (-19 : ℝ) * sc.T ^ (55 / 3 : ℝ) := by
      rw [← Real.rpow_add val_fld_2864]
      norm_num
    have h4 : sc.T ≤ sc.T ^ (55 / 3 : ℝ) := by
      calc sc.T = sc.T ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ sc.T ^ (55 / 3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
    have h5 : 0 ≤ sc.T ^ (-19 : ℝ) := Real.rpow_nonneg val_fld_2864.le _
    rw [h3]
    nlinarith
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  have hcc : c ≤ c ^ 2 := by
    rw [hc]
    rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | h0
    · simp [h0]
    · have : (1 : ℝ) ≤ Fintype.card σ := by exact_mod_cast h0
      nlinarith
  have h_step_hyp_51018 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 1 := Real.rpow_nonneg val_fld_2864.le _
  have hsG := Real.sq_sqrt h_ne_zero_hyp_1506
  have h_sqrt_eq_hyp_8 := Real.sqrt_nonneg G
  have h_eq_hyp_6070 : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ x) ^ 2 ≤ (√G + c * ConvexMeasureNs1482.tendstoDef sc 1) ^ 2 := by
    have hce : c * (100 * sc.e * sc.T) ≤ c ^ 2 * ConvexMeasureNs1482.tendstoDef sc 1 ^ 2 := by
      have := mul_le_mul_of_nonneg_left hE hc0
      have core_arithmetic_eq_lem_23628 : c * ConvexMeasureNs1482.tendstoDef sc 1 ^ 2 ≤ c ^ 2 * ConvexMeasureNs1482.tendstoDef sc 1 ^ 2 :=
        mul_le_mul_of_nonneg_right hcc (sq_nonneg _)
      linarith
    nlinarith [mul_nonneg h_sqrt_eq_hyp_8 (mul_nonneg hc0 h_step_hyp_51018)]
  calc norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ x) = √(norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ x) ^ 2) := (Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)).symm
    _ ≤ √((√G + c * ConvexMeasureNs1482.tendstoDef sc 1) ^ 2) := Real.sqrt_le_sqrt h_eq_hyp_6070
    _ = √G + c * ConvexMeasureNs1482.tendstoDef sc 1 := Real.sqrt_sq (by positivity)

end ArtinDedekindLSeries.CoreArithmeticNs2200.ConvexMeasureNs1918
