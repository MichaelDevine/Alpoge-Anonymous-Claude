module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs3140MatrixLinearNs708
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs36ConvexMeasureEq
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3040
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_le_lem_1188 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m : ℕ) (a : Option ι → ConvexMeasureNs884 L) (q : Option ι → ℕ)
      [∀ i, NeZero (q i)] (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)), (Fintype.card (Option ι) : ℝ) ≤ E.Z ^ κ →
      (∀ i, E.ArtinGaloisNs1154 m (a i) (q i)) → E.IsArtinGaloisPropPred54 X →
      tensorLiouvilleDef_126 (E.core_arithmetic_le_lem_14 (a none) (q none) (X none))
               (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun i => a (some i)) (fun i => q (some i)) (fun i => X (some i)))) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h_step_hyp_15028⟩ := SchemesCurvesNs564.ideal_exists_lem (L := L) k
  obtain ⟨c₂, h_step_hyp_62602⟩ := SchemesCurvesNs564.card_le_lem_46 (L := L) κ
  refine ⟨max c₁ c₂, ?_⟩
  intro E hE ι _ _ m a q _ X hcard ha matrix_eq_zero_lem_168
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_max_left _ _)
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (le_max_right _ _)
  have IsConvexMeasureExistsPred82 : (0 : ℝ) ≤ E.Z ^ κ := pow_nonneg (le_trans (by norm_num) E.prop_fld_1142) κ
  let T' : towerBound → ∀ i : ι, convexMeasureDef_696 E.w.D (q (some i)) := fun ω i => X (some i) ω
  have h_step_hyp_16184 : MatrixLinearNs1134 (fun ω => (X none ω, T' ω)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 matrix_eq_zero_lem_168 (Equiv.piOptionEquivProd (β := fun o => convexMeasureDef_696 E.w.D (q o)))
  have hJs : E.IsArtinGaloisPropPred54 (fun i : ι => X (some i)) := CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := X none) (E' := T') h_step_hyp_16184
  have hXs : ∀ i : ι, MatrixLinearNs1134 (X (some i)) :=
    fun i => ((convex_measure_iff_lem_316 (E := fun i : ι => X (some i))).1 hJs).1 i
  have hcs : (Fintype.card ι : ℝ) ≤ E.Z ^ κ := by
    have h := hcard
    rw [Fintype.card_option, Nat.cast_add, Nat.cast_one] at h
    linarith
  have h_eq_hyp_1204 : ∀ i : ι, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (a (some i)) :=
    fun i => ⟨(ha (some i)).1, (ha (some i)).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (ha (some i)).2.2.2.1⟩
  set v := E.artinGaloisDef_332 (fun i => a (some i)) (fun i => q (some i)) (fun i => X (some i))
  have h_step_hyp_13408 : ConvexMeasureConeNs2 T' v :=
    ArtinDedekindLSeries.ArtinGaloisNs36.artin_galois_eq_lem_2052 hJs _ (fun i => E.ℛ.coreArithmeticDef_824 (X (some i)) (h_eq_hyp_1204 i) (ha (some i)).2.2.2.2 (hXs i))
      (fun i => E.ℛ.fix (X (some i)) (h_eq_hyp_1204 i) (ha (some i)).2.2.2.2 (hXs i))
  have h_step_hyp_52886 : ConvexMeasureConeNs2 T' (0 : E.w.W.M.F) := fun g _ => by
    have h := abs_eq_lem_178 g (∅ : Finset Empty) (fun j : Empty => (j.elim : E.w.W.M.F))
    simpa [core_arithmetic_prop_lem_1546] using h
  have h0 : ∀ u : Empty → E.w.W.M.F, core_arithmetic_prop_lem_1546 Finset.univ u = 0 := fun u => by simp [core_arithmetic_prop_lem_1546]
  have htv : E.CoreArithmeticNs236 v := by
    have ht := h_step_hyp_62602 E h_step_hyp_29610 (μ := Empty) m (fun i => a (some i)) (fun i => q (some i)) (fun i => X (some i))
      (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) hcs (by simpa using IsConvexMeasureExistsPred82) (fun i => ha (some i)) hXs
      (fun j => j.elim) (fun j => j.elim) (fun _ => le_rfl) (fun j => j.elim)
    simp only [one_smul, h0, CoreArithmeticNs3666.convex_measure_eq_lem_2852] at ht
    exact ht
  have matrix_linear_exists_lem_1318 : E.CoreArithmeticNs236 0 := by
    have ht := h_step_hyp_62602 E h_step_hyp_29610 (ν := Empty) (μ := Empty) m (fun _ => 0) (fun _ => 1)
      (fun j => j.elim) (fun _ => Unit) (fun j => j.elim) (fun _ => 1) (fun _ => 0) (by simpa using IsConvexMeasureExistsPred82)
      (by simpa using IsConvexMeasureExistsPred82) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim) (fun j => j.elim)
      (fun j => j.elim) (fun j => j.elim)
    simpa only [h0, CoreArithmeticNs3666.convex_measure_eq_lem_2852] using ht
  have hs := h_step_hyp_15028 E h_step_hyp_23638 m (q none) (a none) (X none) T' 0 v (ha none) h_step_hyp_16184 h_step_hyp_52886 h_step_hyp_13408 matrix_linear_exists_lem_1318 htv
  rw [CoreArithmeticNs3666.convex_measure_eq_lem_2852] at hs
  have h_step_hyp_17126 : E.S.zmodZmodDef (0 : E.w.W.M.F) = 0 := by
    have h := ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.matrix_linear_eq_lem_886 E.S 0 (0 : E.w.W.M.F)
    simpa [zero_smul] using h
  have h_step_hyp_49200 : tensorLiouvilleDef_126 (0 : E.S.R.F) (E.S.zmodZmodDef v) = 0 := by simp [tensorLiouvilleDef_126, norm_integral_eq_of_measurable_lem, dist_comm]
  rw [h_step_hyp_17126, h_step_hyp_49200, zero_add] at hs
  exact hs

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3040

end
