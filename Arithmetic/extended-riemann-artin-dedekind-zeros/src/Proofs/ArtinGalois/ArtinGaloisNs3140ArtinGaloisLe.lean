module

public import Proofs.ArtinGalois.ArtinGaloisNs3140MatrixLinearNs708
public import Proofs.ArtinGalois.ArtinGaloisNs1336ArtinGaloisNe
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart15
public import Proofs.ConvexMeasure.ConvexMeasureNs288DisjointLe12
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois3100
public import Proofs.ArtinGalois.ArtinGaloisNs2302MatrixLinearEq

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3140
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

private theorem artin_galois_le_lem_1056 {X : Type*} [MetricSpace X] [CoreArithmeticNs3666 X] (x y : X) : tensorLiouvilleDef_126 x y = tensorLiouvilleDef_126 y x := by
  simp only [tensorLiouvilleDef_126, dist_comm]
  ring

private theorem artin_galois_prop_lem_1162 (E : SchemesCurvesNs564 L) {m n s : ℕ} {G : ℕ → ArtinGaloisNs950 L} (hG : E.CoreArithmeticNs114 m n G)
    (hs : s ≤ n) : E.Chain2 m s (G s) := by
  obtain ⟨h0, core_arithmetic_exists_lem_630, hle⟩ := hG
  exact ⟨G, ⟨h0, fun i hi => core_arithmetic_exists_lem_630 i (lt_of_lt_of_le hi hs), fun i hi => hle i (le_trans hi hs)⟩, rfl⟩

private theorem artin_galois_le_lem_3226 {Z : ℝ} (IsConvexMeasureExistsPred82 : 2 ≤ Z) (κ k : ℕ) :
    2 * (Z ^ (κ + 1) * (Z ^ (k + κ + 2))⁻¹) ≤ (Z ^ k)⁻¹ := by
  have h_diff_hyp : (0 : ℝ) < Z := by linarith
  have hκ : Z ^ (κ + 1) * (Z ^ (k + κ + 2))⁻¹ = (Z ^ (k + 1))⁻¹ := by
    rw [show k + κ + 2 = (κ + 1) + (k + 1) by ring, pow_add Z (κ + 1) (k + 1), mul_inv, ← mul_assoc,
      mul_inv_cancel₀ (pow_ne_zero _ h_diff_hyp.ne'), one_mul]
  rw [hκ, pow_succ, mul_inv]
  have h1 : 0 < (Z ^ k)⁻¹ := by positivity
  have h2 : 2 * Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h_diff_hyp]
    exact IsConvexMeasureExistsPred82
  nlinarith

theorem artin_galois_prop_of_card_lem_82 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (m r₁ r₂ : ℕ) (F F' : ℕ → ArtinGaloisNs950 L) (t : ι → ℕ × ℕ)
      (q q' : ι → ℕ) [∀ z, NeZero (q z)] [∀ z, NeZero (q' z)] (X : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q z)),
      (Fintype.card ι : ℝ) ≤ E.Z ^ κ → MatrixLinearNs708 E m r₁ r₂ F F' → WittSubspaceNs360 E m r₁ r₂ t q → WittSubspaceNs360 E m r₁ r₂ t q' →
      E.IsArtinGaloisPropPred54 X →
      ∃ X' : ∀ z, towerBound → convexMeasureDef_696 E.w.D (q' z), E.IsArtinGaloisPropPred54 X' ∧ E.artinGaloisDef_130 F F' t q X ≤ E.artinGaloisDef_130 F F' t q' X' + (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨k', c₁, h_step_hyp_16080⟩ := SchemesCurvesNs564.card_le_lem_912 (L := L) κ (k + κ + 2)
  obtain ⟨c₂, h_step_hyp_58062⟩ := SchemesCurvesNs564.artin_galois_le_lem_3648 (L := L) hH k'
  obtain ⟨c₃, hN⟩ := SchemesCurvesNs564.card_le_lem_878 (L := L) κ
  obtain ⟨c₄, h_step_hyp_52054⟩ := ArtinGaloisNs1336.artin_galois_ne_lem_66 (L := L)
  refine ⟨max (max c₁ c₂) (max c₃ c₄), ?_⟩
  intro E hE ι _ _ m r₁ r₂ F F' t q q' _ _ X hι hS hP hP' hX
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_eq_hyp_5152 : E.ConvexMeasureSitesNs2 c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_ne_zero_hyp_986 : E.ConvexMeasureSitesNs2 c₄ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  obtain ⟨hm1, h_mem_hyp_2948, hmn, h_lin_indep_hyp_70, hF, hF', -⟩ := hS
  obtain ⟨ht, hq, h_mem_hyp_18⟩ := hP
  obtain ⟨-, hq', h_mem_hyp_2038⟩ := hP'
  obtain ⟨X', hX', h_le_hyp_8424⟩ := h_step_hyp_52054 E h_ne_zero_hyp_986 m (r₁ + r₂) q q' X hq hq' hX
  refine ⟨X', hX', ?_⟩
  have h_mem_hyp_2456 : ∀ {n s : ℕ} {G : ℕ → ArtinGaloisNs950 L}, E.CoreArithmeticNs114 m n G → s ≤ n → n ≤ r₁ + r₂ →
      E.ArtinGaloisNs1166 m (r₁ + r₂) (E.Z ^ k')⁻¹ (E.IsSubmoduleIffPred (G s)) := by
    intro n s G hG hs hn
    have h_ne_zero_hyp_1822 : (s : ℝ) ≤ E.Z ^ 3 := le_trans (Nat.cast_le.mpr (hs.trans hn)) h_lin_indep_hyp_70
    exact SchemesCurvesNs564.ArtinGaloisNs1166.mono le_rfl (hs.trans hn) le_rfl
      (h_step_hyp_58062 E h_step_hyp_29610 m s (G s) hm1 h_mem_hyp_2948 hmn h_ne_zero_hyp_1822 (artin_galois_prop_lem_1162 E hG hs))
  have h_eq_hyp_5914 : ∀ {n s p : ℕ} {G : ℕ → ArtinGaloisNs950 L}, E.CoreArithmeticNs114 m n G → s ≤ n → ConvexMeasureNs1540 E.w E.sc m p →
      E.ArtinGaloisNs1154 m (E.IsSubmoduleIffPred (G s)) p := fun hG hs hA =>
    ⟨hm1, hmn, h_mem_hyp_2948, ConvexMeasureNs288.convex_measure_eq_lem_7096 E (artin_galois_prop_lem_1162 E hG hs), hA⟩
  have h_sum_le_hyp_20 := h_step_hyp_16080 E h_step_hyp_23638 m (r₁ + r₂) (fun z => E.IsSubmoduleIffPred (F (t z).1)) q q' X X' hι
    (fun z => h_eq_hyp_5914 hF (ht z).1 (h_mem_hyp_18 z)) (fun z => h_eq_hyp_5914 hF (ht z).1 (h_mem_hyp_2038 z))
    (fun z => h_mem_hyp_2456 hF (ht z).1 (Nat.le_add_right _ _)) hq hq' hX hX' h_le_hyp_8424
  have h_step_hyp_38314 := h_step_hyp_16080 E h_step_hyp_23638 m (r₁ + r₂) (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q q' X X' hι
    (fun z => h_eq_hyp_5914 hF' (ht z).2 (h_mem_hyp_18 z)) (fun z => h_eq_hyp_5914 hF' (ht z).2 (h_mem_hyp_2038 z))
    (fun z => h_mem_hyp_2456 hF' (ht z).2 (Nat.le_add_left _ _)) hq hq' hX hX' h_le_hyp_8424
  have h_det_hyp_82 : ∀ z, MatrixLinearNs1134 (X z) := fun z => ((PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316 (E := X)).1 hX).1 z
  have h_step_hyp_16320 : ∀ z, MatrixLinearNs1134 (X' z) := fun z => ((PlacedTensorLiouville.MatrixLinearNs370.convex_measure_iff_lem_316 (E := X')).1 hX').1 z
  have hnA : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X)) ≤ E.Z ^ (κ + 1) := by
    rw [ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 (S := E.S)]
    exact hN E h_eq_hyp_5152 m (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X hι (fun z => h_eq_hyp_5914 hF (ht z).1 (h_mem_hyp_18 z)) h_det_hyp_82
  have hnB : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q' X')) ≤ E.Z ^ (κ + 1) := by
    rw [ArtinDedekindLSeries.ConvexMeasureIncNs.ArtinGaloisNs2302.artin_galois_le_lem_2544 (S := E.S)]
    exact hN E h_eq_hyp_5152 m (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q' X' hι (fun z => h_eq_hyp_5914 hF' (ht z).2 (h_mem_hyp_2038 z)) h_step_hyp_16320
  have h1 := abs_le_lem_896 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q' X'))
  have h2 := abs_le_lem_896 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q' X')) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q' X'))
  rw [artin_galois_le_lem_1056 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q' X')) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X)), artin_galois_le_lem_1056 (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q' X')) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q' X'))] at h2
  have h_diff_hyp : (0 : ℝ) ≤ (E.Z ^ (k + κ + 2))⁻¹ := by
    have : (0 : ℝ) < E.Z := lt_of_lt_of_le (by norm_num) E.prop_fld_1142
    positivity
  have e1 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X)) * dist (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q' X')) ≤ E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 2))⁻¹ :=
    mul_le_mul hnA h_step_hyp_38314 dist_nonneg (le_trans (convex_measure_eq_zero_lem_728 _) hnA)
  have e2 : norm_integral_eq_of_measurable_lem (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F' (t z).2)) q' X')) * dist (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun z => E.IsSubmoduleIffPred (F (t z).1)) q' X')) ≤ E.Z ^ (κ + 1) * (E.Z ^ (k + κ + 2))⁻¹ :=
    mul_le_mul hnB h_sum_le_hyp_20 dist_nonneg (le_trans (convex_measure_eq_zero_lem_728 _) hnB)
  have h_sum_hyp_8 := artin_galois_le_lem_3226 (le_trans (by norm_num) E.prop_fld_1142) κ k
  unfold SchemesCurvesNs564.artinGaloisDef_130
  have h_eq_hyp_8490 := (abs_le.mp h1).2
  have h2' := (abs_le.mp h2).2
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3140

end
