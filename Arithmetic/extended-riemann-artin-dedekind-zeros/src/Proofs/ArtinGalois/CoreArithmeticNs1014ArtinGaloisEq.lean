module
public import Proofs.ArtinGalois.CoreArithmeticNs1014ArtinGaloisLt
public import Proofs.ArtinGalois.ConvexMeasureIncNsArtinGalois2038
public import Proofs.CombinatoricsGraph.FrameCombinatoricsGraphCard
public import Proofs.ConvexMeasure.ArtinGaloisNs776ConvexMeasureLe
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleCombinatoricsGraphEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.CoreArithmeticNs1014
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.Local2.CoreArithmeticNs3248 CombinatoricsGraphNs104

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : SchemesCurvesNs564 L}

section h_step_hyp_44446

variable {S : CoreArithmeticNs3722} {D : Type} [Fintype D] [DecidableEq D]

theorem artin_galois_eq_lem_3882 (X : CoreArithmeticNs2822 S D) : IsConvexMeasureEqPred184 (X.X 0) (mvpoly_poly_eq_lem_28 X.IsAbsLePred26 X.V) := by
  intro ω ω' h
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
  funext c
  simp [CoreArithmeticNs2822.X, CoreArithmeticNs2822.IsAbsEqZeroPred22, CoreArithmeticNs2822.T, h.1, h.2]

theorem artin_galois_eq_lem_3312 (X : CoreArithmeticNs2822 S D) {ω ω' : towerBound} (h_le_hyp_14208 : X.IsAbsLePred26 ω = X.IsAbsLePred26 ω') (hV : X.V ω = X.V ω')
    (hA : X.A ω = X.A ω') : ∀ j, X.T j ω = X.T j ω' ∧ X.IsAbsEqZeroPred22 j ω = X.IsAbsEqZeroPred22 j ω' := by
  have h_mem_hyp_1664 : ∀ j, X.IsAbsEqZeroPred22 j ω = X.IsAbsEqZeroPred22 j ω' := by
    intro j
    funext c
    simp only [CoreArithmeticNs2822.IsAbsEqZeroPred22, hV, hA]
  intro j
  refine ⟨?_, h_mem_hyp_1664 j⟩
  induction j with
  | zero =>
    funext c
    simp only [CoreArithmeticNs2822.T, h_le_hyp_14208]
  | succ j ih =>
    funext c
    simp only [CoreArithmeticNs2822.T, ih, h_mem_hyp_1664 j]

theorem artin_galois_eq_lem_8144 (X : CoreArithmeticNs2822 S D) {ω ω' : towerBound} (h_le_hyp_14208 : X.IsAbsLePred26 ω = X.IsAbsLePred26 ω') (hV : X.V ω = X.V ω')
    (hA : X.A ω = X.A ω') (j : ℕ) : X.X' j ω = X.X' j ω' := by
  obtain ⟨val_fld_2864, ha0⟩ := artin_galois_eq_lem_3312 X h_le_hyp_14208 hV hA j
  obtain ⟨val_fld_5822, polynomial_rings_lt_lem_106⟩ := artin_galois_eq_lem_3312 X h_le_hyp_14208 hV hA (j + 1)
  funext c
  simp only [CoreArithmeticNs2822.X', CoreArithmeticNs2822.X, val_fld_2864, ha0, val_fld_5822, polynomial_rings_lt_lem_106]

end h_step_hyp_44446

theorem IsMatrixLePred24 (hH : Quantitative.IsExpGaloisExistsPred L) : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs662,
    ∀ j < F.S.r, CoreArithmeticNs1634 E.w.toExt {IsArtinGaloisLtPred60 F j} {F.B, wt F j} := by
  refine ⟨0, fun E _ F j hj => ?_⟩
  let ideal_zmod_eventually_lem : Fin F.S.r := ⟨j, hj⟩
  let T : towerBound → convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred := fun ω => F.X.U ω ideal_zmod_eventually_lem
  let T' : towerBound → convexMeasureDef_696 E.w.D F.S.Ω × convexMeasureDef_696 E.w.D F.S.cardSumZmodDef × ((i : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N ((i : ℕ) + 1))) ×
      ({i : Fin F.S.r // i ≠ ideal_zmod_eventually_lem} → convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) :=
    fun ω => (F.X.IsAbsLePred26 ω, F.X.V ω, F.X.A ω, fun i => F.X.U ω i)
  let e0 := Equiv.piSplitAt ideal_zmod_eventually_lem (fun _ : Fin F.S.r => convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred)
  let e : (convexMeasureDef_696 E.w.D F.S.Ω × convexMeasureDef_696 E.w.D F.S.cardSumZmodDef × ((i : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N ((i : ℕ) + 1))) ×
      (Fin F.S.r → convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred)) ≃ (convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred × (convexMeasureDef_696 E.w.D F.S.Ω × convexMeasureDef_696 E.w.D F.S.cardSumZmodDef ×
      ((i : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N ((i : ℕ) + 1))) × ({i : Fin F.S.r // i ≠ ideal_zmod_eventually_lem} → convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred))) :=
    { toFun := fun p => ((e0 p.2.2.2).1, (p.1, p.2.1, p.2.2.1, (e0 p.2.2.2).2))
      invFun := fun p => (p.2.1, p.2.2.1, p.2.2.2.1, e0.symm (p.1, p.2.2.2.2))
      left_inv := fun p => by simp
      right_inv := fun p => by simp }
  have hP : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 T T') := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 F.X.deriv_norm_eventually_lem e
  obtain ⟨-, hT', -⟩ := convex_measure_iff_lem_102.1 hP
  have hU : MatrixLinearNs1134 F.X.U := by
    obtain ⟨-, h_step_hyp_7532, -⟩ := convex_measure_iff_lem_102.1 (F.X.deriv_norm_eventually_lem : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F.X.IsAbsLePred26 (mvpoly_poly_eq_lem_28 F.X.V (mvpoly_poly_eq_lem_28 F.X.A F.X.U))))
    obtain ⟨-, hAU, -⟩ := convex_measure_iff_lem_102.1 h_step_hyp_7532
    exact (convex_measure_iff_lem_102.1 hAU).2.1
  have h_step_hyp_25466 : ∀ k (hk : k < F.S.r), MatrixLinearNs1134 fun ω => F.X.U ω ⟨k, hk⟩ := fun k hk => (convex_measure_iff_lem_316.1 hU).1 ⟨k, hk⟩
  have h_eq_hyp_1204 : ∀ k, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m' (F.e k) := fun k =>
    ⟨F.prop_fld_1336.trans F.combinatorics_graph_le_lem_680, F.prop_fld_2122, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, ArtinGaloisNs1214.ArtinGaloisNs776.convex_measure_le_lem_2688 F k⟩
  have hcone := (closed_abs_eq_lem_2 (X := E.w.W.M.F) T').1
  have hoff : ∀ k, k ≠ j → ConvexMeasureConeNs2 T' (IsArtinGaloisLtPred60 F k) := by
    intro k hkj
    by_cases hk : k < F.S.r
    · have h_eq_hyp_9734 : IsConvexMeasureEqPred184 (fun ω => F.X.U ω ⟨k, hk⟩) T' := by
        intro ω ω' h
        have coeff_ne_zero_of_val_lem : (⟨k, hk⟩ : Fin F.S.r) ≠ ideal_zmod_eventually_lem := fun h' => hkj (congrArg Fin.val h')
        exact congrArg (fun p => p.2.2.2 ⟨⟨k, hk⟩, coeff_ne_zero_of_val_lem⟩) h
      rw [IsArtinGaloisLtPred60, dif_pos hk]
      exact ConvexMeasureConeNs2.mono (E.ℛ.fix _ (h_eq_hyp_1204 k) F.val_fld_1712 (h_step_hyp_25466 k hk)) h_eq_hyp_9734
    · rw [IsArtinGaloisLtPred60, dif_neg hk]
      exact hcone.zero
  have hX' : ∀ i : ℕ, IsConvexMeasureEqPred184 (F.X.X' i) T' := by
    intro i ω ω' h
    simp only [T', Prod.mk.injEq] at h
    exact artin_galois_eq_lem_8144 F.X h.1 h.2.1 h.2.2.1 i
  have h_eq_hyp_2368 : ConvexMeasureConeNs2 T' F.artinGaloisDef_1102 := by
    refine hcone.core_arithmetic_prop_lem_1546 fun i _ => hcone.smul _ _ ?_
    exact ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 (hT'.1.convex_measure_eq_lem_7476 (hX' i))) (hX' i)
  have core_arithmetic_prop_lem_1342 : ConvexMeasureConeNs2 T' (IsMatrixLinearExistsPred212 F (j + 1)) := hcone.core_arithmetic_prop_lem_1546 fun i _ => hoff _ (by omega)
  have h_step_hyp_61424 : MatrixLinearNs1134 (F.X.X 0) := by
    have h0 := F.X.matrix_linear_eq_of_zmod_lem_106 0 (Nat.zero_le _)
    have h1 := (convex_measure_iff_lem_102.1 (convex_measure_iff_lem_102.1 h0).2.1).1
    exact (convex_measure_iff_lem_316.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have h_step_hyp_10232 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m (E.convex_measure_ne_zero_lem_166 F.v) :=
    ⟨F.artin_galois_le_lem_3760.1, F.artin_galois_le_lem_3760.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, F.artin_galois_le_lem_3760.2.2.2.1⟩
  have hfB : IsConvexMeasureEqPred184 (F.X.X 0) T' := by
    intro ω ω' h
    simp only [T', Prod.mk.injEq] at h
    exact artin_galois_eq_lem_3882 F.X ω ω' (by simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]; exact ⟨h.1, h.2.1⟩)
  have hB : ConvexMeasureConeNs2 T' F.B := ConvexMeasureConeNs2.mono (E.ℛ.fix (F.X.X 0) h_step_hyp_10232 F.artin_galois_le_lem_3760.2.2.2.2 h_step_hyp_61424) hfB
  have hR : ConvexMeasureConeNs2 T (IsArtinGaloisLtPred60 F j) := by
    rw [IsArtinGaloisLtPred60, dif_pos hj]
    exact E.ℛ.fix _ (h_eq_hyp_1204 j) F.val_fld_1712 (h_step_hyp_25466 j hj)
  refine ArtinDedekindLSeries.ConvexMeasureIncNs.artin_galois_prop_lem_2038 hP ?_ ?_
  · intro y hy
    rw [Set.mem_singleton_iff.1 hy]
    exact hR
  · intro z hz
    rcases hz with rfl | hz
    · exact hB
    · rw [Set.mem_singleton_iff.1 hz]
      exact hcone.box _ core_arithmetic_prop_lem_1342 _ (hcone.smul _ _ h_eq_hyp_2368)

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.CoreArithmeticNs1014

end
