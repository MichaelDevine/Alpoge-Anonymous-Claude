module

public import Proofs.ArtinGalois.ArtinGaloisNs942MatrixLinearNs2588
public import Proofs.ArtinGalois.ArtinGaloisNs168ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs828ConvexMeasureLe
public import Proofs.ArtinGalois.ArtinGaloisNs2634ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs2948ArtinGaloisEqPart2
public import Proofs.ConvexMeasure.ArtinGaloisNs776ConvexMeasureLe
public import Proofs.ArtinGalois.QuantitativeConvexMeasureEqPart7
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.ConvexMeasure.AnalyticZeroFreeBoxConvexMeasureLe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.ArtinGaloisNs2784
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field CombinatoricsGraphNs104

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs434

variable {E : SchemesCurvesNs564 L}

theorem core_arithmetic_prop_of_zmod_lem_76 (F : E.ArtinGaloisNs662) : MatrixLinearNs1134 fun ω (j : Fin F.S.r) => (MatrixLinearNs2588 F j ω, F.X.U ω j) := by
  have h := F.X.matrix_linear_eq_of_zmod_lem_106 F.S.r le_rfl
  let e : ((i : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N i)) ×
      ((i : Fin (F.S.r + 1 - F.S.r)) → convexMeasureDef_696 E.w.D (F.S.N (F.S.r + (i : ℕ)))) × (Fin F.S.r → convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) ≃
      ((j : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N j) × convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) ×
        ((i : Fin (F.S.r + 1 - F.S.r)) → convexMeasureDef_696 E.w.D (F.S.N (F.S.r + (i : ℕ)))) :=
    { toFun := fun p => (fun j => (p.1 j - Local2.CoreArithmeticNs3248.zmodDef_106 (F.S.N j) (p.2.2 j), p.2.2 j), p.2.1)
      invFun := fun q => (fun j => (q.1 j).1 + Local2.CoreArithmeticNs3248.zmodDef_106 (F.S.N j) (q.1 j).2, q.2,
        fun j => (q.1 j).2)
      left_inv := fun p => by
        obtain ⟨a, b, c⟩ := p
        simp only [sub_add_cancel]
      right_inv := fun q => by
        obtain ⟨a, b⟩ := q
        refine Prod.ext (funext fun j => ?_) rfl
        simp }
  have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω (j : Fin F.S.r) => (MatrixLinearNs2588 F j ω, F.X.U ω j))
      (fun ω (i : Fin (F.S.r + 1 - F.S.r)) => F.X.X (F.S.r + i) ω)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h e
  exact MatrixLinearNs1134.computable_eq_lem_10 h2

theorem artin_galois_eq_lem_3758 (F : E.ArtinGaloisNs662) : MatrixLinearNs1134 (F.X.X 0) := by
  have h := F.X.matrix_linear_eq_of_zmod_lem_106 0 (Nat.zero_le _)
  have h1 := MatrixLinearNs1134.computable_eq_lem_10 (MatrixLinearNs1134.snd h)
  exact (convex_measure_iff_lem_316.1 h1).1 ⟨0, by omega⟩

def artinGaloisDef_1192 (F : E.ArtinGaloisNs662) (k : Fin F.S.r) :=
  mvpoly_poly_eq_lem_28 (fun ω (j : Fin F.S.r) => MatrixLinearNs2588 F j ω) fun ω (j : {j : Fin F.S.r // j ≠ k}) => F.X.U ω j.1

theorem artin_galois_eq_lem_770 (F : E.ArtinGaloisNs662) (k : Fin F.S.r) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => F.X.U ω k) (artinGaloisDef_1192 F k)) := by
  have hU := core_arithmetic_prop_of_zmod_lem_76 F
  have key := ConvexMeasureNs878.convex_measure_prop_of_bij_lem_18 hU
    (f := fun x : ((j : Fin F.S.r) → convexMeasureDef_696 E.w.D (F.S.N j) × convexMeasureDef_696 E.w.D F.S.IsDetNormEqPred) =>
      ((x k).2, ((fun j => (x j).1), fun j : {j : Fin F.S.r // j ≠ k} => (x j.1).2)))
  refine key ⟨?_, ?_⟩
  · intro x y hxy
    simp only [Prod.mk.injEq] at hxy
    obtain ⟨hk, h1, h2⟩ := hxy
    funext j
    refine Prod.ext (congrFun h1 j) ?_
    by_cases hj : j = k
    · subst hj; exact hk
    · exact congrFun h2 ⟨j, hj⟩
  · rintro ⟨a, b, c⟩
    refine ⟨fun j => (b j, if hj : j = k then a else c ⟨j, hj⟩), ?_⟩
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp
    · funext j
      simp [j.2]

theorem artin_galois_ne_lem_58 (F : E.ArtinGaloisNs662) (k j : Fin F.S.r) : IsConvexMeasureEqPred184 (MatrixLinearNs2588 F j) (artinGaloisDef_1192 F k) := by
  intro ω ω' h
  simp only [artinGaloisDef_1192, mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
  exact congrFun h.1 j

theorem artin_galois_eq_lem_6720 (F : E.ArtinGaloisNs662) {j k : Fin F.S.r} (hj : j ≠ k) :
    IsConvexMeasureEqPred184 (fun ω => F.X.U ω j) (artinGaloisDef_1192 F k) := by
  intro ω ω' h
  simp only [artinGaloisDef_1192, mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
  exact congrFun h.2 ⟨j, hj⟩

abbrev coreArithmeticDef_646 (F : E.ArtinGaloisNs662) (j : Fin F.S.r) : E.w.W.M.F :=
  (E.A⁻¹ * (F.σ j).toNNReal) • IsMvpolyPolyIdealEqZeroPred12 E.w.W fun ω => F.X.U ω j

abbrev polynomial_rings_eq_of_ideal_lem (F : E.ArtinGaloisNs662) : E.w.W.M.F :=
  E.artinGaloisDef_332 (fun j : Fin F.S.r => F.e j) (fun _ => F.S.IsDetNormEqPred) (fun j ω => F.X.U ω j) ⊞₂ E.A⁻¹ • artinGaloisDef_930 F

theorem artin_galois_lt_lem_286 (F : E.ArtinGaloisNs662) : E.A⁻¹ • artinGaloisDef_552 F = core_arithmetic_prop_lem_1546 Finset.univ (coreArithmeticDef_646 F) := by
  unfold artinGaloisDef_552
  rw [AnalyticZeroFree.convex_measure_eq_lem_336]
  congr 1
  funext j
  exact (mul_smul _ _ _).symm

theorem combinatorics_graph_lt_lem_578 (E : SchemesCurvesNs564 L) : 0 < E.A := by
  unfold SchemesCurvesNs564.A
  exact Real.toNNReal_pos.2 (mul_pos E.g.val_fld_5168 (by linarith [E.prop_fld_1142]))

theorem artin_galois_eq_zero_lem_326 (F : E.ArtinGaloisNs662) (hr : F.S.r ≠ 0) :
    F.B.integrable_integral_eq_of_tendsto_lem = 0 ∧ (polynomial_rings_eq_of_ideal_lem F).integrable_integral_eq_of_tendsto_lem = 0 ∧ (E.A⁻¹ • artinGaloisDef_552 F).integrable_integral_eq_of_tendsto_lem = 0 ∧
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (polynomial_rings_eq_of_ideal_lem F)) (E.S.zmodZmodDef (E.A⁻¹ • artinGaloisDef_552 F)) = tensorLiouvilleDef_126 (polynomial_rings_eq_of_ideal_lem F) (E.A⁻¹ • artinGaloisDef_552 F) := by
  have hP := core_arithmetic_prop_of_zmod_lem_76 F
  have hZU : ∀ j : Fin F.S.r, MatrixLinearNs1134 fun ω => (MatrixLinearNs2588 F j ω, F.X.U ω j) := fun j => (convex_measure_iff_lem_316.1 hP).1 j
  have h_mem_hyp_862 : ∀ j : Fin F.S.r, Loc (MatrixLinearNs2588 F j) := fun j => (MatrixLinearNs1134.computable_eq_lem_10 (hZU j)).1
  have h_eq_hyp_1366 : ∀ j : Fin F.S.r, MatrixLinearNs1134 fun ω => F.X.U ω j := fun j => MatrixLinearNs1134.snd (hZU j)
  have hLU : ∀ j : Fin F.S.r, Loc fun ω => F.X.U ω j := fun j => (h_eq_hyp_1366 j).1
  have h_step_hyp_61424 := artin_galois_eq_lem_3758 F
  have h_eq_hyp_1204 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m (E.convex_measure_ne_zero_lem_166 F.v) :=
    ⟨F.artin_galois_le_lem_3760.1, F.artin_galois_le_lem_3760.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, F.artin_galois_le_lem_3760.2.2.2.1⟩
  have hBN : ConvexMeasureConeNs14 F.B := E.ℛ.coreArithmeticDef_824 (F.X.X 0) h_eq_hyp_1204 F.artin_galois_le_lem_3760.2.2.2.2 h_step_hyp_61424
  have h_le_hyp_2026 := Ext.convex_measure_prop_lem_88 E.w.toExt
  have h_step_hyp_2094 : ConvexMeasureConeNs22 {x : E.w.W.M.F | ConvexMeasureConeNs14 x} := ⟨by
      have h0 := convex_measure_eq_lem_3042 (W := E.w.W)
        (Loc.convex_measure_eq_lem_7476 (hLU ⟨0, Nat.pos_of_ne_zero hr⟩) (Z' := fun _ : towerBound => ()) (fun _ _ _ => rfl))
      rwa [convex_measure_eq_zero_lem_312] at h0, fun c x hx => h_le_hyp_2026.2.2 c x hx, fun x hx y hy => h_le_hyp_2026.2.1 x y hx hy⟩
  have h_step_hyp_13944 : ∀ j : Fin F.S.r, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m' (F.e j) := fun j =>
    ⟨le_trans F.prop_fld_1336 F.combinatorics_graph_le_lem_680, F.prop_fld_2122, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, ArtinGaloisNs1214.ArtinGaloisNs776.convex_measure_le_lem_2688 F j⟩
  have h_mem_hyp_1210 : ∀ j : Fin F.S.r, ConvexMeasureConeNs14 (E.ℛ.matrix_linear_exists_lem_470 (F.e j) F.S.IsDetNormEqPred fun ω => F.X.U ω j) := fun j =>
    E.ℛ.coreArithmeticDef_824 _ (h_step_hyp_13944 j) F.val_fld_1712 (h_eq_hyp_1366 j)
  have h_step_hyp_53930 : ∀ j : Fin F.S.r, ConvexMeasureConeNs2 (fun ω => F.X.U ω j) (E.ℛ.matrix_linear_exists_lem_470 (F.e j) F.S.IsDetNormEqPred fun ω => F.X.U ω j) := fun j =>
    E.ℛ.fix _ (h_step_hyp_13944 j) F.val_fld_1712 (h_eq_hyp_1366 j)
  have h_step_hyp_16150 : ConvexMeasureConeNs14 (polynomial_rings_eq_of_ideal_lem F) :=
    h_step_hyp_2094.box _ (h_step_hyp_2094.core_arithmetic_prop_lem_1546 fun j _ => h_mem_hyp_1210 j) _
      (h_step_hyp_2094.smul _ _ (h_step_hyp_2094.core_arithmetic_prop_lem_1546 fun j _ => h_step_hyp_2094.smul _ _ (convex_measure_eq_lem_3042 (h_mem_hyp_862 j))))
  have h_le_hyp_9900 : ConvexMeasureConeNs14 (E.A⁻¹ • artinGaloisDef_552 F) :=
    h_step_hyp_2094.smul _ _ (h_step_hyp_2094.core_arithmetic_prop_lem_1546 fun j _ => h_step_hyp_2094.smul _ _ (convex_measure_eq_lem_3042 (hLU j)))
  refine ⟨hBN.integrable_integral_eq_of_tendsto_lem, h_step_hyp_16150.integrable_integral_eq_of_tendsto_lem, h_le_hyp_9900.integrable_integral_eq_of_tendsto_lem, ?_⟩
  have hgr : ∀ i : Fin F.S.r, ∃ u' : E.w.W.M.F, Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs (coreArithmeticDef_646 F i) ∧ Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs u' ∧
      FilteredRingGrading.ConvexMeasureShiftNs (coreArithmeticDef_646 F i) u' ∧ FilteredRingGrading.WittSubspacePointsNs4 (coreArithmeticDef_646 F i) u' (polynomial_rings_eq_of_ideal_lem F) ∧
      ∀ j ∈ Finset.univ, FilteredRingGrading.WittSubspacePointsNs4 (coreArithmeticDef_646 F i) u' (coreArithmeticDef_646 F j) := by
    intro i
    obtain ⟨u', hu', h_eq_hyp_3362, h_step_hyp_48446, h_le_hyp_13218⟩ :=
      ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_eq_lem_19906 (h := E.w.toConvexMeasureReductionNs) (artin_galois_eq_lem_770 F i) (E.A⁻¹ * (F.σ i).toNNReal)
    have h_eq_hyp_6646 := (closed_abs_eq_lem_2 (X := E.w.W.M.F) (artinGaloisDef_1192 F i)).1
    have hK : ConvexMeasureConeNs22 {y : E.w.W.M.F | FilteredRingGrading.WittSubspacePointsNs4 (coreArithmeticDef_646 F i) u' y} :=
      ⟨h_le_hyp_13218 0 h_step_hyp_2094.zero h_eq_hyp_6646.zero, fun c x hx => h_eq_hyp_3362.convex_measure_eq_lem_3316 hx c,
        fun x hx y hy => h_eq_hyp_3362.convex_measure_eq_lem_6714 hx hy⟩
    refine ⟨u', Quantitative.CoreArithmeticNs3832.smul (Quantitative.core_arithmetic_eq_lem_18084 (hLU i)) _, hu', h_eq_hyp_3362, ?_, fun j _ => ?_⟩
    · refine hK.box _ (hK.core_arithmetic_prop_lem_1546 fun j _ => ?_) _ (hK.smul _ _ (hK.core_arithmetic_prop_lem_1546 fun j _ => ?_))
      · by_cases hj : j = i
        · subst hj; exact h_step_hyp_48446 _ (h_step_hyp_53930 j)
        · exact h_le_hyp_13218 _ (h_mem_hyp_1210 j) (ConvexMeasureConeNs2.mono (h_step_hyp_53930 j) (artin_galois_eq_lem_6720 F hj))
      · exact h_le_hyp_13218 _ (h_step_hyp_2094.smul _ _ (convex_measure_eq_lem_3042 (h_mem_hyp_862 j)))
          (h_eq_hyp_6646.smul _ _ (ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 (h_mem_hyp_862 j)) (artin_galois_ne_lem_58 F i j)))
    · by_cases hj : j = i
      · subst hj; exact h_eq_hyp_3362.convex_measure_eq_lem_3640
      · exact h_le_hyp_13218 _ (h_step_hyp_2094.smul _ _ (convex_measure_eq_lem_3042 (hLU j)))
          (h_eq_hyp_6646.smul _ _ (ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 (hLU j)) (artin_galois_eq_lem_6720 F hj)))
  choose u' hu' using hgr
  rw [artin_galois_lt_lem_286 F]
  exact ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs168.artin_galois_eq_lem_5986 E.S Finset.univ (coreArithmeticDef_646 F) u' (polynomial_rings_eq_of_ideal_lem F)
    (Finset.univ_nonempty_iff.2 ⟨⟨0, Nat.pos_of_ne_zero hr⟩⟩) fun i _ => hu' i

end ArtinGaloisNs434

theorem artin_galois_le_lem_2916 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs662, E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) →
      E.S.b F.B (E.S.nu_2 (ArtinGaloisNs942.artinGaloisDef_738 F ⊞₂ ArtinGaloisNs942.artinGaloisDef_930 F)) + tensorLiouvilleDef_126 F.B (ArtinGaloisNs942.artinGaloisDef_552 F) -
          E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b F.B (E.S.nu_2 ((ArtinGaloisNs942.artinGaloisDef_738 F ⊞₂ ArtinGaloisNs942.artinGaloisDef_930 F) ⊞₂ ArtinGaloisNs942.artinGaloisDef_552 F)) := by
  intro k
  obtain ⟨κ, c1, hN⟩ := ArtinGaloisNs828.abs_le_lem_2132 (L := L)
  obtain ⟨k', c2, hR⟩ := artin_galois_eq_zero_lem_104 (L := L) κ k
  refine ⟨0, max c1 c2, fun E hE F _ => ?_⟩
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_sum_hyp_8 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have := E.g.val_fld_5168
    have : 0 < E.Z := by linarith
    positivity
  by_cases hr : F.S.r = 0
  · have h0 : ArtinGaloisNs942.artinGaloisDef_552 F = 0 := by
      haveI : IsEmpty (Fin F.S.r) := by rw [hr]; infer_instance
      simp [ArtinGaloisNs942.artinGaloisDef_552, core_arithmetic_prop_lem_1546, Finset.univ_eq_empty]
    rw [h0, convex_measure_eq_lem_2852, convex_measure_eq_zero_lem_128]
    linarith
  obtain ⟨matrix_linear_le_lem_1332, nu, normSumDef_16⟩ := hN E (hE.mono (le_max_left _ _)) F
  obtain ⟨coreArithmeticDef_2210, mu, submodule_eq_lem_196, h_step_hyp_50860⟩ := ArtinGaloisNs434.artin_galois_eq_zero_lem_326 F hr
  have hA := ArtinGaloisNs434.combinatorics_graph_lt_lem_578 E
  have h_step_hyp_46682 : ∀ y : E.w.W.M.F, E.A • (E.A⁻¹ • y) = y := fun y => by
    rw [← mul_smul, mul_inv_cancel₀ hA.ne', one_smul]
  have ex : ArtinGaloisNs942.artinGaloisDef_738 F ⊞₂ ArtinGaloisNs942.artinGaloisDef_930 F = E.A • ArtinGaloisNs434.polynomial_rings_eq_of_ideal_lem F := by
    unfold ArtinGaloisNs942.artinGaloisDef_738
    rw [ArtinGaloisNs434.polynomial_rings_eq_of_ideal_lem, convex_measure_eq_lem_5054, h_step_hyp_46682]
  have mvpolyPolyMvpolyDef_202 : (ArtinGaloisNs942.artinGaloisDef_738 F ⊞₂ ArtinGaloisNs942.artinGaloisDef_930 F) ⊞₂ ArtinGaloisNs942.artinGaloisDef_552 F =
      E.A • (ArtinGaloisNs434.polynomial_rings_eq_of_ideal_lem F ⊞₂ E.A⁻¹ • ArtinGaloisNs942.artinGaloisDef_552 F) := by
    rw [convex_measure_eq_lem_5054, ← ex, h_step_hyp_46682]
  have h_step_hyp_15998 : tensorLiouvilleDef_126 F.B (ArtinGaloisNs942.artinGaloisDef_552 F) = (E.A : ℝ) * tensorLiouvilleDef_126 F.B (E.A⁻¹ • ArtinGaloisNs942.artinGaloisDef_552 F) := by
    rw [CoreArithmeticNs2318.convex_measure_eq_lem_5064, NNReal.coe_inv, ← mul_assoc,
      mul_inv_cancel₀ (NNReal.coe_ne_zero.2 hA.ne'), one_mul]
  have h_step_hyp_746 : tensorLiouvilleDef_126 (E.S.zmodZmodDef (ArtinGaloisNs434.polynomial_rings_eq_of_ideal_lem F)) (E.S.zmodZmodDef (E.A⁻¹ • ArtinGaloisNs942.artinGaloisDef_552 F)) -
      tensorLiouvilleDef_126 (ArtinGaloisNs434.polynomial_rings_eq_of_ideal_lem F) (E.A⁻¹ • ArtinGaloisNs942.artinGaloisDef_552 F) ≤ (E.Z ^ k')⁻¹ := by
    rw [h_step_hyp_50860, sub_self]
    exact inv_nonneg.2 (pow_nonneg (by linarith) _)
  have h := hR E (hE.mono (le_max_right _ _)) F.B (ArtinGaloisNs434.polynomial_rings_eq_of_ideal_lem F) (E.A⁻¹ • ArtinGaloisNs942.artinGaloisDef_552 F) coreArithmeticDef_2210 mu submodule_eq_lem_196 matrix_linear_le_lem_1332 nu
    normSumDef_16 h_step_hyp_746
  rw [mvpolyPolyMvpolyDef_202, ex, h_step_hyp_15998]
  exact h

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942.ArtinGaloisNs2784

end
