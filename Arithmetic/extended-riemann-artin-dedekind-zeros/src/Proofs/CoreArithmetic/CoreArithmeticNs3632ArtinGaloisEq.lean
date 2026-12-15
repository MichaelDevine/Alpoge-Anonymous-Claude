module

public import Proofs.CoreArithmetic.CoreArithmeticNs3632GenCoreArithmetic936
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesConvexMeasureEqPart2
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
public import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2
public import Proofs.ConvexMeasure.ConvexMeasureNs1482ConvexMeasure1572
public import Proofs.CoreArithmetic.CoreArithmeticNs3198CoreArithmeticLe
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs398SumLe1408

@[expose] public section

open scoped NNReal

noncomputable section

namespace ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.CoreArithmeticNs2200 ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs810

theorem artin_galois_eq_lem_2052 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {Γ ι : Type} {Z : towerBound → Γ} (s : Finset ι) (u : ι → w.A.M.F)
    (hu : ∀ i ∈ s, ConvexMeasureConeNs2 Z (u i)) : ConvexMeasureConeNs2 Z (core_arithmetic_prop_lem_1546 s u) := by
  unfold core_arithmetic_prop_lem_1546
  have key : ∀ l : List ι, (∀ i ∈ l, ConvexMeasureConeNs2 Z (u i)) → ConvexMeasureConeNs2 Z ((l.map u).foldr (· ⊞₂ ·) 0) := by
    intro l
    induction l with
    | nil => intro _; exact ArtinDedekindLSeries.ConvexMeasureNs1482.ConvexMeasureNs1524.zmod_eventually_lem_12 Z
    | cons a l ih =>
      intro h
      simp only [List.map_cons, List.foldr_cons]
      exact (closed_abs_eq_lem_2 Z).1.box _ (h a (by simp)) _ (ih fun i hi => h i (by simp [hi]))
  exact key _ fun i hi => hu i (Finset.mem_toList.1 hi)

theorem core_arithmetic_eq_of_inj_lem_40 {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_step_hyp_49496] (e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ) {q' : σ → ℕ} :
    Function.Injective fun X : Box q' => (e.convexMeasureDef_64 X, e.polynomialRingsDef_204 X) := by
  intro X Y h
  simp only [Prod.mk.injEq] at h
  funext α
  by_cases hα : e.IsCoreArithmeticExistsPred238 α
  · simpa [CombinatoricsGraphPairNs.polynomialRingsDef_204, hα] using congrFun h.2 α
  · simpa [CombinatoricsGraphPairNs.convexMeasureDef_64, hα] using congrFun h.1 α

theorem core_arithmetic_prop_of_card_lem {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_step_hyp_49496] {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (ha : e.MatrixLinearNs364 a q) (h_le_hyp_7376 : e.MatrixLinearNs364 a Q) (matrix_linear_eq_lem_2406 : a ≤ 2)
    (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (hlo : 3 ≤ sc.lo) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (h_le_hyp_10888 : 1 ≤ Hn) (val_fld_2332 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (matrix_eq_zero_lem_168 : 4 ≤ J)
    (h_step_hyp_30378 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_step_hyp_55370 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.ConvexMeasureNs1206 sc (e.matrix_linear_prop_lem_860 a Q α) (st' α)) (h_step_hyp_48312 : ∀ π, w.ConvexMeasureNs1206 sc (Q (e.lo π)) (st' (e.lo π))) :
    MatrixLinearExpansionNs (convex_measure_prop_lem_130 1 e.convexMeasureDef_64 (zmodDef_262 e h_le_hyp_7376 (fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun π => (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988)))
      (convex_measure_prop_lem_130 1 e.convexMeasureDef_64 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988))
      (ConvexMeasureNs1482.tendstoDef sc 2 * Real.sqrt (Fintype.card σ)) := by
  have val_fld_5822 : (1 : ℝ) ≤ sc.T := le_trans (one_le_pow₀ (by norm_num)) hT.1
  have val_fld_2864 : (0 : ℝ) < sc.T := by linarith
  have h_step_hyp_23300 : (Fintype.card Pl : ℝ) ≤ Fintype.card σ := by
    have h := Fintype.card_congr e
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] at h
    exact_mod_cast (show Fintype.card Pl ≤ Fintype.card σ by omega)
  have hσ1 : (1 : ℝ) ≤ Real.sqrt (Fintype.card σ) :=
    Real.one_le_sqrt.mpr (by exact_mod_cast Fintype.card_pos)
  have h_sum_hyp_8 : (Fintype.card Pl : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1 ≤ ConvexMeasureNs1482.tendstoDef sc 2 := by
    have e1 : ConvexMeasureNs1482.tendstoDef sc 1 = sc.T ^ (-(1 / 3 : ℝ)) := by unfold ConvexMeasureNs1482.tendstoDef; norm_num
    have e2 : ConvexMeasureNs1482.tendstoDef sc 2 = sc.T ^ (-(1 / 9 : ℝ)) := by unfold ConvexMeasureNs1482.tendstoDef; norm_num
    rw [e1, e2]
    calc (Fintype.card Pl : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) ≤ sc.T ^ (1 / 1000 : ℝ) * sc.T ^ (-(1 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right (h_step_hyp_23300.trans hσ) (Real.rpow_nonneg val_fld_2864.le _)
      _ = sc.T ^ ((1 / 1000 : ℝ) + -(1 / 3)) := (Real.rpow_add val_fld_2864 _ _).symm
      _ ≤ sc.T ^ (-(1 / 9 : ℝ)) := Real.rpow_le_rpow_of_exponent_le val_fld_5822 (by norm_num)
  have h_step_hyp_51018 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 2 := Real.rpow_nonneg val_fld_2864.le _
  have hfin : (Fintype.card Pl : ℝ) * ConvexMeasureNs1482.tendstoDef sc 1 ≤ ConvexMeasureNs1482.tendstoDef sc 2 * Real.sqrt (Fintype.card σ) :=
    h_sum_hyp_8.trans (le_mul_of_one_le_right h_step_hyp_51018 hσ1)
  have hP := CombinatoricsGraphNs398.combinatorics_graph_prop_of_zmod_lem_32 h_le_hyp_7376 (fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988) (fun π => (h_step_hyp_48312 π).toArtinGaloisNs814.toConvexMeasureNs1988)
    (e₁ := ConvexMeasureNs1482.tendstoDef sc 1) (Real.rpow_nonneg val_fld_2864.le _)
    (fun X hX π => CoreArithmeticNs3198.core_arithmetic_prop_of_card_lem_16 ha h_le_hyp_7376 matrix_linear_eq_lem_2406 hT hlo hσ hw hwH h_le_hyp_10888 val_fld_2332 matrix_eq_zero_lem_168 h_step_hyp_30378 hQ h_step_hyp_55370 J' h_step_hyp_48312 X hX π)
  intro X hX
  exact (hP X hX).trans hfin

theorem core_arithmetic_prop_of_card_lem_22 {w : AnalyticZeroFree.CombinatoricsGraphNs232} {sc : CoreArithmeticNs3364} {σ Pl h_step_hyp_49496 : Type} [Fintype σ] [DecidableEq σ] [Nonempty σ] [Fintype Pl] [DecidableEq Pl]
    [Fintype h_step_hyp_49496] {e : CombinatoricsGraphPairNs Pl h_step_hyp_49496 σ} {q Q : σ → ℕ} [∀ α, NeZero (q α)] [∀ α, NeZero (Q α)] {a : ℕ}
    [∀ α, NeZero (e.matrix_linear_prop_lem_860 a q α)] [∀ α, NeZero (e.matrix_linear_prop_lem_860 a Q α)] (ha : e.MatrixLinearNs364 a q) (h_le_hyp_7376 : e.MatrixLinearNs364 a Q) (matrix_linear_eq_lem_2406 : a ≤ 2)
    (hT : ConvexMeasureNs1482.IsTendstoEqPred20 sc) (hσ : (Fintype.card σ : ℝ) ≤ sc.T ^ (1 / 1000 : ℝ)) {wi : ℤ} {Hn J : ℝ} (hw : 0 ≤ wi)
    (hwH : (wi : ℝ) ≤ Hn) (h_le_hyp_10888 : 1 ≤ Hn) (val_fld_2332 : ∀ π, Hn * J * q (e.lo π) ≤ q (e.up π)) (matrix_eq_zero_lem_168 : 4 ≤ J)
    (h_step_hyp_30378 : ∀ π, Hn * sc.T ^ 4 * Q (e.lo π) ≤ Q (e.up π)) (hQ : ∀ α, (q α : ℝ) * sc.T ^ 10 ≤ Q α)
    (h_step_hyp_55370 : ∀ α, Real.log (Q α) ≤ sc.T ^ (1 / 1000 : ℝ)) {st' : σ → ℕ → ℝ → ℝ≥0}
    (J' : ∀ α, w.ConvexMeasureNs1206 sc (e.matrix_linear_prop_lem_860 a Q α) (st' α)) (h_step_hyp_48312 : ∀ π, w.ConvexMeasureNs1206 sc (Q (e.lo π)) (st' (e.lo π))) :
    MatrixLinearExpansionNs (ideal_exists_lem 1 e.convexMeasureDef_64 e.polynomialRingsDef_204 (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988))
      (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988)
      (ConvexMeasureNs1482.tendstoDef sc 2 * Real.sqrt (Fintype.card σ)) := by
  classical
  intro X hX
  have h_card_eq_hyp_30 : ∀ α, MatrixLinearNs1134 fun o => X o α := (convex_measure_iff_lem_316.1 hX).1
  have hXI : CombinatoricsGraphNs454 fun α o => X o α := (convex_measure_iff_lem_316.1 hX).2
  set u : σ → w.A.M.F := fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988.Y fun o => X o α with hu
  have h_step_hyp_11858 : ∀ α, ConvexMeasureConeNs2 (fun o => X o α) (u α) := fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988.fix _ (h_card_eq_hyp_30 α)
  have h_step_hyp_32366 : ∀ α, ConvexMeasureConeNs14 (u α) := fun α => convex_measure_mem_lem_406 w.A.prod ((J' α).toArtinGaloisNs814.toConvexMeasureNs1988.mean _ (h_card_eq_hyp_30 α))
  obtain ⟨K, hK, h_step_hyp_31588, hKN⟩ := convex_measure_mem_lem_294 hXI (x := u) fun α => ⟨h_step_hyp_32366 α, h_step_hyp_11858 α⟩
  have hy : (ConvexMeasureNs1988.coreArithmeticDef_34 fun α => (J' α).toArtinGaloisNs814.toConvexMeasureNs1988).Y X =
      core_arithmetic_prop_lem_1546 (Finset.univ.filter fun α => ¬ e.IsCoreArithmeticExistsPred238 α) u ⊞₂ core_arithmetic_prop_lem_1546 (Finset.univ.filter fun α => e.IsCoreArithmeticExistsPred238 α) u := by
    have hU : (Finset.univ : Finset σ) =
        (Finset.univ.filter fun α => ¬ e.IsCoreArithmeticExistsPred238 α) ∪ Finset.univ.filter fun α => e.IsCoreArithmeticExistsPred238 α := by
      ext α; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]; tauto
    show core_arithmetic_prop_lem_1546 Finset.univ u = _
    rw [← hK.core_arithmetic_eq_of_disjoint_lem_6 (Finset.disjoint_filter.2 fun _ _ h h' => h h') fun i _ => h_step_hyp_31588 i]
    exact congrArg (core_arithmetic_prop_lem_1546 · u) hU
  have hm : ∀ T : Finset σ, (core_arithmetic_prop_lem_1546 T u).integrable_integral_eq_of_tendsto_lem = 0 := fun T => ConvexMeasureConeNs14.integrable_integral_eq_of_tendsto_lem (hKN _ (hK.core_arithmetic_mem_lem_430 fun i _ => h_step_hyp_31588 i))
  have hsplit : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun o (i : {α // ¬ e.IsCoreArithmeticExistsPred238 α}) => X o i) (fun o (i : {α // ¬¬ e.IsCoreArithmeticExistsPred238 α}) => X o i)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX (Equiv.piEquivPiSubtypeProd (fun α => ¬ e.IsCoreArithmeticExistsPred238 α) fun α => ZMod (e.matrix_linear_prop_lem_860 a Q α))
  have hI : Indep (fun o => e.convexMeasureDef_64 (X o)) (fun o => e.polynomialRingsDef_204 (X o)) := by
    refine (convex_measure_iff_lem_102.1 hsplit).2.2.mono (fun ω ω' h => ?_) (fun ω ω' h => ?_)
    · funext α; by_cases hα : e.IsCoreArithmeticExistsPred238 α
      · simp [CombinatoricsGraphPairNs.convexMeasureDef_64, hα]
      · simpa [CombinatoricsGraphPairNs.convexMeasureDef_64, hα] using congrFun h ⟨α, hα⟩
    · funext α; by_cases hα : e.IsCoreArithmeticExistsPred238 α
      · simpa [CombinatoricsGraphPairNs.polynomialRingsDef_204, hα] using congrFun h ⟨α, not_not.2 hα⟩
      · simp [CombinatoricsGraphPairNs.polynomialRingsDef_204, hα]
  have hx : ConvexMeasureConeNs2 (fun o => e.convexMeasureDef_64 (X o)) (core_arithmetic_prop_lem_1546 (Finset.univ.filter fun α => ¬ e.IsCoreArithmeticExistsPred238 α) u) :=
    artin_galois_eq_lem_2052 _ u fun α hα => (h_step_hyp_11858 α).mono fun ω ω' h => by
      have hα' : ¬ e.IsCoreArithmeticExistsPred238 α := (Finset.mem_filter.1 hα).2
      simpa [CombinatoricsGraphPairNs.convexMeasureDef_64, hα'] using congrFun h α
  have hx' : ConvexMeasureConeNs2 (fun o => e.polynomialRingsDef_204 (X o)) (core_arithmetic_prop_lem_1546 (Finset.univ.filter fun α => e.IsCoreArithmeticExistsPred238 α) u) :=
    artin_galois_eq_lem_2052 _ u fun α hα => (h_step_hyp_11858 α).mono fun ω ω' h => by
      have hα' : e.IsCoreArithmeticExistsPred238 α := (Finset.mem_filter.1 hα).2
      simpa [CombinatoricsGraphPairNs.polynomialRingsDef_204, hα'] using congrFun h α
  rw [convex_measure_eq_of_inj_lem_46 1 (core_arithmetic_eq_of_inj_lem_40 e) _ X hX hI hx hx' (hm _) (hm _) hy, dist_self]
  exact mul_nonneg (Real.rpow_nonneg (le_trans (by positivity) hT.1) _)
    (Real.sqrt_nonneg _)

end ArtinDedekindLSeries.CoreArithmeticNs2200.CoreArithmeticNs3632
