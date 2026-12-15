module

public import Proofs.ArtinGalois.ArtinGaloisNs798ZmodZmodLe
public import Proofs.ArtinGalois.ArtinGaloisNs686ArtinGaloisNe
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem log_card_le_lem_312 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] (x y : X) : tensorLiouvilleDef_126 x y = tensorLiouvilleDef_126 y x := by
  simp only [tensorLiouvilleDef_126, dist_comm]
  ring

private theorem log_card_le_lem_38 (E : SchemesCurvesNs564 L) (hE : E.ConvexMeasureSitesNs2 7) :
    (Fintype.card E.w.D : ℝ) * Real.log (E.top : ℝ) ≤ E.sc.T := by
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.prop_fld_1142
  have hP1 : (1 : ℝ) ≤ (E.P : ℝ) := by exact_mod_cast E.p.1.P.prop.one_lt.le
  have hP0 : (0 : ℝ) < (E.P : ℝ) := lt_of_lt_of_le one_pos hP1
  have htop : ((E.top : ℕ) : ℝ) = (E.P : ℝ) ^ ⌈E.Z ^ 5⌉₊ := by simp [SchemesCurvesNs564.top]
  rw [htop, Real.log_pow]
  have h_log_le_hyp_12 : (Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ) ≤ Real.log E.Z := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos hP0 _) E.pow_le
  have h_log_card_le_hyp_24 : Real.log E.Z ≤ E.Z := (Real.log_le_sub_one_of_pos h_diff_hyp).trans (by linarith)
  have hceil : (⌈E.Z ^ 5⌉₊ : ℝ) ≤ E.Z ^ 5 + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have h_lt_hyp_1888 : E.Z ≤ E.Z ^ 6 := by
    calc E.Z = E.Z ^ 1 := (pow_one _).symm
      _ ≤ E.Z ^ 6 := pow_le_pow_right₀ val_fld_588 (by norm_num)
  calc (Fintype.card E.w.D : ℝ) * (⌈E.Z ^ 5⌉₊ * Real.log (E.P : ℝ))
        = (⌈E.Z ^ 5⌉₊ : ℝ) * ((Fintype.card E.w.D : ℝ) * Real.log (E.P : ℝ)) := by ring
    _ ≤ (E.Z ^ 5 + 1) * E.Z := by
        apply mul_le_mul hceil (h_log_le_hyp_12.trans h_log_card_le_hyp_24) _ (by positivity)
        exact mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hP1)
    _ ≤ E.Z ^ 7 := by
        nlinarith [mul_nonneg (sub_nonneg.2 h_lt_hyp_1888) (by linarith : (0 : ℝ) ≤ E.Z - 1),
          mul_nonneg h_diff_hyp.le (by linarith [E.prop_fld_1142] : (0 : ℝ) ≤ E.Z - 2)]
    _ ≤ E.sc.T := hE.2.1

theorem card_le_lem_1156 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r : ℕ) (a : ν → ConvexMeasureNs884 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (Ê : ν → towerBound → convexMeasureDef_696 E.w.D (E.P ^ r)) {Γ : Type} [Fintype Γ]
      (V : towerBound → Γ) (z : E.w.W.M.F), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (m : ℝ) ≤ E.Z →
      (r : ℝ) ≤ E.Z ^ 3 → (∀ i, E.ArtinGaloisNs1154 m (a i) (q i)) → (∀ i, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (a i)) →
      (∀ i, E.SchemesCurvesNs40 m r (q i)) → E.IsArtinGaloisPropPred54 X → MatrixLinearNs1134 (fun ω => ((fun i => Ê i ω), V ω)) →
      (∀ i, card_abs_prod_le_lem (fun ω => Ê i ω ≠ E.tensor_liouville_le_lem_2 r (X i) ω) ≤ E.sc.τ / 8) → E.CoreArithmeticNs236 z → norm_integral_eq_of_measurable_lem z ≤ E.Z ^ κ → ConvexMeasureConeNs2 V z →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.artinGaloisDef_332 a q X)) (E.S.zmodZmodDef z) ≤ (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h_step_hyp_16080⟩ := card_le_lem_912 (L := L) κ (k + κ + 1)
  obtain ⟨c₂, hST⟩ := ArtinGaloisNs686.card_le_lem_944 (L := L) κ (k + 1)
  refine ⟨k', max (max c₁ c₂) 7, ?_⟩
  intro E hE ν _ _ m r a q _ X Ê Γ _ V z hν _hm hr h_step_hyp_23190 h_abs_mem_hyp_16 h_step_hyp_59220 hX h_step_hyp_34696 h_step_hyp_48690 hz h_mem_hyp_3560 hzV
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_step_hyp_20750 : E.ConvexMeasureSitesNs2 7 := hE.mono (le_max_right _ _)
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.prop_fld_1142
  have h_eq_hyp_5682 : r ≤ ⌈E.Z ^ 5⌉₊ := by
    have h5 : (r : ℝ) ≤ E.Z ^ 5 := hr.trans (pow_le_pow_right₀ val_fld_588 (by norm_num))
    exact_mod_cast h5.trans (Nat.le_ceil _)
  obtain ⟨CombinatoricsGraphNs270, h_step_hyp_13500, hres⟩ := ArtinGaloisNs798.combinatorics_graph_exists_lem_296 E r h_eq_hyp_5682 Ê V h_step_hyp_34696
  have h_le_hyp_5766 : ∀ i, q i ≤ E.top := fun i => by
    rcases (h_step_hyp_59220 i).2.2 with h | h
    · exact le_trans (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero (NeZero.ne _))) h
    · exact h.le
  have h_step_hyp_47112 : ∀ i, E.SchemesCurvesNs40 m r E.top := fun i =>
    ⟨(h_step_hyp_59220 i).1.trans (by exact_mod_cast h_le_hyp_5766 i), (h_step_hyp_59220 i).2.1.trans (h_le_hyp_5766 i), Or.inr rfl⟩
  have h_step_hyp_30154 : ∀ i, E.ArtinGaloisNs1154 m (a i) E.top := fun i => by
    obtain ⟨h1, h2, h3, h4, h5, -⟩ := h_step_hyp_23190 i
    exact ⟨h1, h2, h3, h4, h5.trans (by exact_mod_cast h_le_hyp_5766 i), log_card_le_lem_38 E h_step_hyp_20750⟩
  haveI : ∀ i : ν, NeZero ((fun _ : ν => E.top) i) := fun _ => E.val_fld_1974
  have hXs : E.IsArtinGaloisPropPred54 (q := fun _ : ν => E.top) CombinatoricsGraphNs270 := CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := fun ω i => CombinatoricsGraphNs270 i ω) (E' := V) h_step_hyp_13500
  have h_mem_hyp_2808 : ∀ i, card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (X i) o ≠ E.tensor_liouville_le_lem_2 r (CombinatoricsGraphNs270 i) o) ≤ E.sc.τ / 8 := fun i => by
    rw [hres i]
    have he : (fun o => E.tensor_liouville_le_lem_2 r (X i) o ≠ Ê i o) = (fun o => Ê i o ≠ E.tensor_liouville_le_lem_2 r (X i) o) :=
      funext fun o => propext ne_comm
    rw [he]
    exact h_step_hyp_48690 i
  have hdist := h_step_hyp_16080 E h_step_hyp_23638 m r a q (fun _ => E.top) X CombinatoricsGraphNs270 hν h_step_hyp_23190 h_step_hyp_30154 h_abs_mem_hyp_16 h_step_hyp_59220 h_step_hyp_47112 hX hXs h_mem_hyp_2808
  have h_step_hyp_15028 := hST E h_step_hyp_29610 m a (fun _ => E.top) CombinatoricsGraphNs270 V z hν h_step_hyp_30154 h_step_hyp_13500 hz hzV
  have hlip := abs_le_lem_896 (E.S.zmodZmodDef z) (E.S.zmodZmodDef (E.artinGaloisDef_332 a q X))
    (E.S.zmodZmodDef (E.artinGaloisDef_332 a (fun _ => E.top) CombinatoricsGraphNs270))
  have h_step_hyp_16176 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef z) = norm_integral_eq_of_measurable_lem z := ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 (S := E.S) z
  have hκ : E.Z ^ κ * (E.Z ^ (k + κ + 1))⁻¹ = (E.Z ^ (k + 1))⁻¹ := by
    rw [show k + κ + 1 = κ + (k + 1) by ring, pow_add, mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ h_diff_hyp.ne'), one_mul]
  have h_sum_hyp_8 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef z) * dist (E.S.zmodZmodDef (E.artinGaloisDef_332 a q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 a (fun _ => E.top) CombinatoricsGraphNs270)) ≤
      (E.Z ^ (k + 1))⁻¹ := by
    rw [h_step_hyp_16176, ← hκ]
    exact mul_le_mul h_mem_hyp_3560 hdist dist_nonneg (by positivity)
  have hfin : 2 * (E.Z ^ (k + 1))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_succ, mul_inv]
    have h1 : 0 < (E.Z ^ k)⁻¹ := by positivity
    have h2 : 2 * E.Z⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one h_diff_hyp]
      linarith [E.prop_fld_1142]
    nlinarith
  rw [log_card_le_lem_312] at h_step_hyp_15028 ⊢
  have h3 := (abs_le.mp hlip).2
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564

end
