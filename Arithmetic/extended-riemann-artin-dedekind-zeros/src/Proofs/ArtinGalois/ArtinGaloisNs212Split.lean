module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sum534
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.ArtinGaloisNs1278ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs1888CoreArithmeticInj
public import Proofs.ArtinGalois.ArtinGaloisNs1888ConvexMeasure528
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ArtinGalois.SchemesCurvesNs564LogCardLePart3
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart10
public import Proofs.ArtinGalois.SchemesCurvesNs564SumMem1200
public import Proofs.ConvexMeasure.MatrixLinearNs370ModelMvpolyPolyEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs344ConeConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart3
public import Proofs.ArtinGalois.FieldArtinGaloisEqPart15
public import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureEq

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs212

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem split (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ inf_place_fld_8 k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (core_arithmetic_eq_lem_17920 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → towerBound → convexMeasureDef_696 E.w.D q) (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q'),
      E.IsArtinGaloisPropPred136 inf_place_fld_8 core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 →
    ∀ f : κ → SchemesCurvesNs564.ArtinGaloisNs950 L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → core_arithmetic_eq_lem_17920 k = core_arithmetic_eq_lem_17920 k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
    ∀ (r N : ℕ), (∀ b V, E.sumDef_312 (SchemesCurvesNs564.sumDef_534 core_arithmetic_eq_lem_17920 f b) V ≤ r) →
      (r : ℝ) ≤ E.Z ^ 3 → E.SchemesCurvesNs40 m r q' → q' = N * E.P ^ r → N.Coprime E.P →
      tensorLiouvilleDef_126 (E.artinGaloisDef_484 core_arithmetic_eq_lem_17920 f q' artinGaloisDef_1172 ⊞₂ E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) (E.artinGaloisDef_602 core_arithmetic_eq_lem_17920 N X artinGaloisDef_1172) ≤ E.logCardDef_2 κ q + (E.Z ^ k)⁻¹ := by
  intro inf_place_fld_8 k
  obtain ⟨k', c₁, h₁⟩ := SchemesCurvesNs564.card_le_lem_1156 (L := L) inf_place_fld_8 k
  obtain ⟨c₂, h₂⟩ := SchemesCurvesNs564.artin_galois_le_lem_806 hH k'
  obtain ⟨c₃, h₃⟩ := SchemesCurvesNs564.card_le_lem_46 (L := L) inf_place_fld_8
  refine ⟨max c₁ (max c₂ c₃), ?_⟩
  intro E hE ι κ _ _ _ _ core_arithmetic_eq_lem_17920 m q q' _ _ X artinGaloisDef_1172 hF f hf hd r N ht hr hS hq hN
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_max_left _ _)
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have h_eq_hyp_5152 : E.ConvexMeasureSitesNs2 c₃ := hE.mono ((le_max_right _ _).trans (le_max_right _ _))
  have hU := (ArtinDedekindLSeries.ArtinGaloisNs1888.core_arithmetic_prop_of_inj_lem_2 E core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 inf_place_fld_8 hF).1
  obtain ⟨hm1, h_mem_hyp_2948, -, h_le_hyp_12378, -, -, h_step_hyp_43460, -, h_eq_hyp_8330, -, -, -⟩ := hF
  have hmn : m ≤ E.sc.n := by exact_mod_cast h_mem_hyp_2948.trans E.prop_fld_2272
  have matrix_linear_eq_lem_13028 : (1 : ℝ) ≤ E.Z := by linarith [E.prop_fld_1142]
  have val_fld_4070 : N ≠ 0 := by
    rintro rfl
    exact NeZero.ne q' (by rw [hq, zero_mul])
  haveI : NeZero N := ⟨val_fld_4070⟩
  set T : towerBound → ι → convexMeasureDef_696 E.w.D q' := fun o b => artinGaloisDef_1172 b o with h_step_hyp_60652
  set T' : towerBound → κ → convexMeasureDef_696 E.w.D q := fun o k => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o with h_step_hyp_27412
  set V : towerBound → ι → convexMeasureDef_696 E.w.D N := fun o b => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) N (E.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 b) o) with h_step_hyp_56340
  have hUp : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 T T') := hU
  have hUT : MatrixLinearNs1134 T := MatrixLinearNs1134.computable_eq_lem_10 hUp
  have hUT' : MatrixLinearNs1134 T' := MatrixLinearNs1134.snd hUp
  have h_step_hyp_39754 : ∀ b, MatrixLinearNs1134 (artinGaloisDef_1172 b) := fun b => MatrixLinearNs1134.mvpoly_poly_eq_lem hUT b
  have h_eq_hyp_4596 := ArtinGaloisNs1278.artin_galois_eq_of_coprime_lem E artinGaloisDef_1172 hUT r N hq hN
  have hUV : MatrixLinearNs1134 V := MatrixLinearNs1134.snd h_eq_hyp_4596
  have h_mem_hyp_3372 : IsConvexMeasureEqPred184 V T := by
    intro ω ω' h
    funext b
    have hb : artinGaloisDef_1172 b ω = artinGaloisDef_1172 b ω' := congrFun h b
    simp only [h_step_hyp_56340]
    change zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) N (core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (artinGaloisDef_1172 b ω)) = zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) N (core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (artinGaloisDef_1172 b ω'))
    rw [hb]
  set G : ι → SchemesCurvesNs564.ArtinGaloisNs950 L := fun b => SchemesCurvesNs564.sumDef_534 core_arithmetic_eq_lem_17920 f b with h_step_hyp_17858
  have hG : ∀ b τ j, G b τ j ≤ m := by
    intro b τ j
    show ∑ k ∈ Finset.univ.filter (fun k => core_arithmetic_eq_lem_17920 k = b), f k τ j ≤ m
    by_cases h0 : ∃ k₀ ∈ Finset.univ.filter (fun k => core_arithmetic_eq_lem_17920 k = b), f k₀ τ j ≠ 0
    · obtain ⟨k₀, hk₀, coeff_ne_zero_of_val_lem⟩ := h0
      rw [Finset.sum_eq_single_of_mem k₀ hk₀ fun k hk h_le_hyp_916 => ?_]
      · exact hf k₀ τ j
      · have e1 := (Finset.mem_filter.1 hk).2
        have e2 := (Finset.mem_filter.1 hk₀).2
        exact hd k₀ k (Ne.symm h_le_hyp_916) (e2.trans e1.symm) τ j coeff_ne_zero_of_val_lem
    · push_neg at h0
      rw [Finset.sum_eq_zero h0]
      exact Nat.zero_le _
  have h_step_hyp_23190 : ∀ b, E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (G b)) q' := fun b => E.artin_galois_prop_lem_2568 (G b) (hG b) hm1 hmn h_mem_hyp_2948 h_eq_hyp_8330
  have h_step_hyp_36928 : ∀ b, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (E.IsSubmoduleIffPred (G b)) :=
    fun b => ⟨hm1, hmn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (h_step_hyp_23190 b).2.2.2.1⟩
  have h_step_hyp_3440 : ∀ b, E.convex_measure_ne_zero_lem_166 (fun τ j k => if k < G b τ j then (1 : ℝ≥0) else 0) = E.IsSubmoduleIffPred (G b) := by
    intro b
    funext τ k μ
    simp only [SchemesCurvesNs564.convex_measure_ne_zero_lem_166, SchemesCurvesNs564.IsSubmoduleIffPred]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp
  have h_abs_mem_hyp_16 : ∀ b, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (E.IsSubmoduleIffPred (G b)) := by
    intro b
    have h := h₂ E h_step_hyp_29610 m r (fun τ j k => if k < G b τ j then (1 : ℝ≥0) else 0) (G b) hm1 h_mem_hyp_2948 hmn hr (hG b)
      (by rw [h_step_hyp_3440]; exact (h_step_hyp_23190 b).2.2.2.1) (by rw [h_step_hyp_3440]; intro _ _ _; exact le_rfl) (ht b)
    rwa [h_step_hyp_3440] at h
  have h_step_hyp_45836 : ∀ b, ConvexMeasureConeNs2 T (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (G b)) q' (artinGaloisDef_1172 b)) := by
    intro b g hg
    refine E.ℛ.fix (artinGaloisDef_1172 b) (h_step_hyp_36928 b) h_eq_hyp_8330 (h_step_hyp_39754 b) g ?_
    funext ω
    exact congrFun (congrFun hg ω) b
  have h_step_hyp_26190 : ConvexMeasureConeNs2 T (E.artinGaloisDef_484 core_arithmetic_eq_lem_17920 f q' artinGaloisDef_1172) := (closed_abs_eq_lem_2 T).1.core_arithmetic_prop_lem_1546 fun b _ => h_step_hyp_45836 b
  have h_le_hyp_2026 := AnalyticZeroFree.Field.Ext.convex_measure_prop_lem_88 E.w.toExt
  have h_step_hyp_2094 : ConvexMeasureConeNs22 {x : E.w.W.M.F | ConvexMeasureConeNs14 x} := ⟨by
      have h0 := convex_measure_eq_lem_3042 (W := E.w.W) (Loc.convex_measure_eq_lem_7476 hUT'.1 (Z' := fun _ : towerBound => ()) (fun _ _ _ => rfl))
      rwa [convex_measure_eq_zero_lem_312] at h0, fun c x hx => h_le_hyp_2026.2.2 c x hx, fun x hx y hy => h_le_hyp_2026.2.1 x y hx hy⟩
  have h_le_hyp_5110 : ConvexMeasureConeNs14 (E.artinGaloisDef_484 core_arithmetic_eq_lem_17920 f q' artinGaloisDef_1172) :=
    h_step_hyp_2094.core_arithmetic_prop_lem_1546 fun b _ => E.ℛ.coreArithmeticDef_824 (artinGaloisDef_1172 b) (h_step_hyp_36928 b) h_eq_hyp_8330 (h_step_hyp_39754 b)
  have h_mem_hyp_3406 : ConvexMeasureConeNs2 T' (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) := convex_measure_eq_lem_6708 hUT'.1
  have hAN : ConvexMeasureConeNs14 (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) := convex_measure_eq_lem_3042 hUT'.1
  have h_mem_hyp_2876 : ConvexMeasureConeNs2 T (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) := ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 hUV.1) h_mem_hyp_3372
  have h_finrank_le_hyp_134 : ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) := convex_measure_eq_lem_3042 hUV.1
  have h_step_hyp_26658 : PlacedTensorLiouville.MatrixLinearNs370.Indep V T' := (MatrixLinearNs1134.mvpoly_poly_val_le_lem hUp).mono h_mem_hyp_3372 (fun _ _ h => h)
  have h_eq_hyp_7876 : E.artinGaloisDef_602 core_arithmetic_eq_lem_17920 N X artinGaloisDef_1172 = IsMvpolyPolyIdealEqZeroPred12 E.w.W V ⊞₂ E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 := (convex_measure_eq_zero_lem_1022 (W := E.w.W) h_step_hyp_26658).1
  have hsplit := ArtinDedekindLSeries.ArtinGaloisNs1888.convex_measure_prop_lem_528 E.w hUp h_step_hyp_26190 h_mem_hyp_2876 h_mem_hyp_3406 h_mem_hyp_3406 h_le_hyp_5110 h_finrank_le_hyp_134 hAN hAN
  have hnA : tensorLiouvilleDef_126 (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) = E.logCardDef_2 κ q := by
    rw [convex_measure_eq_zero_lem_266, show E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 = IsMvpolyPolyIdealEqZeroPred12 E.w.W T' from rfl, SchemesCurvesNs564.log_card_eq_lem_40 E T' hUT',
      SchemesCurvesNs564.logCardDef_2, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow]
    ring
  have h_log_hyp_274 : Real.log (Fintype.card (ι → convexMeasureDef_696 E.w.D N)) ≤ E.Z ^ inf_place_fld_8 := by
    refine le_trans ?_ h_step_hyp_43460
    rw [SchemesCurvesNs564.logCardDef_2, Fintype.card_fun, Fintype.card_fun, ZMod.card]
    push_cast
    rw [Real.log_pow, Real.log_pow, ← mul_assoc]
    have h_dvd_hyp_224 : (N : ℝ) ≤ q' := by
      rw [hq]
      exact_mod_cast Nat.le_mul_of_pos_right N (pow_pos (Nat.pos_of_ne_zero (NeZero.ne E.P)) r)
    have hN1 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero val_fld_4070
    gcongr
  have h_supp_subset_hyp_32 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) ≤ E.Z ^ inf_place_fld_8 := by
    have h2 := SchemesCurvesNs564.log_card_eq_lem_40 E V hUV
    have hp : (1 : ℝ) ≤ E.Z ^ inf_place_fld_8 := one_le_pow₀ matrix_linear_eq_lem_13028
    have h0 := convex_measure_eq_zero_lem_728 (IsMvpolyPolyIdealEqZeroPred12 E.w.W V)
    nlinarith
  have h_ne_hyp_258 : E.CoreArithmeticNs236 (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) := by
    have h := h₃ E h_eq_hyp_5152 (ν := Empty) (μ := Unit) m (fun _ => 0) (fun _ => 1) (fun _ _ => 0)
      (fun _ => ι → convexMeasureDef_696 E.w.D N) (fun _ => V) (fun _ => 0) (fun _ => 1)
      (by simp only [Fintype.card_empty, Nat.cast_zero]; positivity)
      (by simp only [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ matrix_linear_eq_lem_13028)
      (fun e => e.elim) (fun e => e.elim) (fun _ => hUV) (fun _ => h_log_hyp_274) (fun e => e.elim) (fun _ => le_rfl)
    simpa [Finset.univ_eq_empty, Finset.univ_unique] using h
  have h_step_hyp_602 := h₁ E h_step_hyp_23638 (ν := ι) m r (fun b => E.IsSubmoduleIffPred (G b)) (fun _ => q') artinGaloisDef_1172 (fun b => E.tensor_liouville_le_lem_2 r (artinGaloisDef_1172 b)) V
    (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) h_le_hyp_12378 h_mem_hyp_2948 hr h_step_hyp_23190 h_abs_mem_hyp_16 (fun _ => hS) hUT h_eq_hyp_4596
    (fun b => by rw [ConvexMeasureNs506.abs_eq_zero_lem_78 (fun o h => h rfl)]; linarith [E.sc.core_arithmetic_lt_lem_244]) h_ne_hyp_258 h_supp_subset_hyp_32
    (convex_measure_eq_lem_6708 hUV.1)
  have h_step_hyp_26672 := E.S.res.convex_measure_le_lem_922 (E.artinGaloisDef_484 core_arithmetic_eq_lem_17920 f q' artinGaloisDef_1172) (IsMvpolyPolyIdealEqZeroPred12 E.w.W V)
  rw [h_eq_hyp_7876, hsplit.2, hnA]
  have : tensorLiouvilleDef_126 (E.artinGaloisDef_484 core_arithmetic_eq_lem_17920 f q' artinGaloisDef_1172) (IsMvpolyPolyIdealEqZeroPred12 E.w.W V) ≤ (E.Z ^ k)⁻¹ := h_step_hyp_26672.trans h_step_hyp_602
  linarith

end ArtinDedekindLSeries.ArtinGaloisNs212

end
