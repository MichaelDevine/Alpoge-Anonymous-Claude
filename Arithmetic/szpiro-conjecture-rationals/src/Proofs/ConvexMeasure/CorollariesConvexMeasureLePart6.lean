module
public import Proofs.ConvexMeasure.CorollariesNormIntegral
public import Proofs.ConvexMeasure.CorollariesConvexMeasureDvdPart5
public import Proofs.ConvexMeasure.CorollariesConvexMeasureMemPart4
public import Proofs.ConvexMeasure.CorollariesNormSum14
public import Proofs.ConvexMeasure.CorollariesAbsLt548
public import Proofs.ConvexMeasure.CorollariesConvexMeasureEqPart11
public import Proofs.ConvexMeasure.CorollariesConvexMeasureDvdPart6

@[expose] public section

namespace Corollaries

open AbcStatement Real MeasureTheory UpperHalfPlane CongruenceSubgroup
open scoped MatrixGroups ModularForm ENNReal

private lemma convex_measure_le_lem_3792 : exp (-4 * π) ≤ 1 / 8 := by
  have h1 : 4 * π + 1 ≤ exp (4 * π) := Real.add_one_le_exp _
  have h2 : (8 : ℝ) ≤ exp (4 * π) := by linarith [Real.pi_gt_three]
  rw [show -4 * π = -(4 * π) by ring, Real.exp_neg, inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num) h2

private lemma convex_measure_le_lem_1390 : 4 * ENNReal.ofReal (exp (-4 * π)) ≤ 1 / 2 := by
  have h : 4 * ENNReal.ofReal (exp (-4 * π)) = ENNReal.ofReal (4 * exp (-4 * π)) := by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have h2 : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) := by
    rw [ENNReal.ofReal_div_of_pos two_pos]; simp
  rw [h, h2]
  exact ENNReal.ofReal_le_ofReal (by linarith [convex_measure_le_lem_3792])

private lemma convex_measure_le_lem_1972 {P L c : ℝ≥0∞} (hP : P ≠ ⊤) (hc : c ≤ 1 / 2)
    (h : P ≤ L + c * P) : P ≤ 2 * L := by
  have h1 : c * P ≤ P / 2 := by
    calc c * P ≤ 1 / 2 * P := by gcongr
      _ = P / 2 := by rw [one_div, ENNReal.div_eq_inv_mul]
  have h3 : P / 2 ≤ L := by
    have := tsub_le_iff_right.mpr (h.trans (add_le_add le_rfl h1))
    rwa [ENNReal.sub_half hP] at this
  calc P = P / 2 + P / 2 := (ENNReal.add_halves P).symm
    _ = 2 * (P / 2) := (two_mul _).symm
    _ ≤ 2 * L := by gcongr

theorem convex_measure_lt_lem_378 : IsConvexMeasureEqPred54 := by
  intro h_step_hyp_62488 h_step_hyp_53350 M f hM
  have prop_fld_1538 : (0 : ℝ) < M := by exact_mod_cast hM
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have h_step_hyp_39280 : ∀ (γ : SL(2, ℤ)) (Y : ℝ), 0 < Y →
      normIntegralDef ((f : ℍ → ℂ) ∣[(2 : ℤ)] γ) (ideal_exists_lem M Y) ≠ ⊤ := by
    intro γ Y hY
    obtain ⟨b, polynomial_rings_eq_lem_496, hb⟩ := has_sum_dvd_lem_4 hM f γ
    exact (h_step_hyp_62488 _ M Y b prop_fld_1538 hY polynomial_rings_eq_lem_496 hb).2
  have h_step_hyp_15028 : ∀ Y : ℝ, ideal_exists_lem 1 Y ⊆ ideal_exists_lem M Y := fun Y τ hτ ↦
    ⟨hτ.1, lt_of_lt_of_le hτ.2.1 hM1, hτ.2.2⟩
  have hcover : ∀ (h : ℍ → ℂ) (Y : ℝ),
      normIntegralDef h (ModularGroup.fd ∩ {τ | Y ≤ τ.im}) ≤
        normIntegralDef h (ideal_exists_lem 1 Y) + normIntegralDef (h ∣[(2 : ℤ)] ModularGroup.T⁻¹) (ideal_exists_lem 1 Y) := by
    intro h Y
    calc normIntegralDef h (ModularGroup.fd ∩ {τ | Y ≤ τ.im})
        ≤ normIntegralDef h (ideal_exists_lem 1 Y ∪ (fun τ ↦ ModularGroup.T⁻¹ • τ) '' ideal_exists_lem 1 Y) :=
          sum_le_lem_1300 _ (abs_le_lem_288 Y)
      _ ≤ _ := convex_measure_le_lem_1654 _ _ _
      _ = _ := by rw [h_step_hyp_53350 h ModularGroup.T⁻¹ _ (measurable_prop_lem_28 1 Y)]
  have hfd : ∀ σ : SL(2, ℤ) ⧸ Gamma0 M,
      normIntegralDef ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd ≠ ⊤ := by
    intro σ
    have hY : (0 : ℝ) < 1 / 2 := by norm_num
    have hsub : ModularGroup.fd ⊆ ModularGroup.fd ∩ {τ | 1 / 2 ≤ τ.im} :=
      fun τ hτ ↦ ⟨hτ, abs_le_lem_1058 hτ⟩
    refine ne_top_of_le_ne_top ?_ ((sum_le_lem_1300 _ hsub).trans (hcover _ _))
    rw [← SlashAction.slash_mul]
    exact ENNReal.add_ne_top.mpr
      ⟨ne_top_of_le_ne_top (h_step_hyp_39280 _ _ hY) (sum_le_lem_1300 _ (h_step_hyp_15028 _)),
        ne_top_of_le_ne_top (h_step_hyp_39280 _ _ hY) (sum_le_lem_1300 _ (h_step_hyp_15028 _))⟩
  have hP := convex_measure_dvd_of_sum_lem hM f hfd
  refine ⟨hP, ?_⟩
  rw [hP]
  set P := ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, normIntegralDef ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd
    with h_step_hyp_50862
  have h_ne_hyp_344 : P ≠ ⊤ := hP ▸ ENNReal.ofReal_ne_top
  have h_step_hyp_52586 : ∀ Y : ℝ,
      ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, normIntegralDef ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ideal_exists_lem M Y) =
        M * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M, normIntegralDef ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ideal_exists_lem 1 Y) := by
    intro Y
    simp_rw [sum_mem_lem_408 _ M Y]
    have hs := fun (g : ℍ → ℂ) (γ : SL(2, ℤ)) ↦ h_step_hyp_53350 g γ _ (measurable_prop_lem_28 1 Y)
    simp_rw [← hs]
    rw [Summable.tsum_finsetSum (fun _ _ ↦ ENNReal.summable)]
    simp_rw [convex_measure_dvd_of_sum_lem_2 f _ (fun h ↦ normIntegralDef h (ideal_exists_lem 1 Y))]
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have matrix_linear_le_lem_796 : ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      normIntegralDef ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ideal_exists_lem 1 1) ≤ 2 * P := by
    calc _ ≤ ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
          (normIntegralDef ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ModularGroup.fd +
            normIntegralDef (((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ∣[(2 : ℤ)] ModularGroup.T) ModularGroup.fd) := by
          refine ENNReal.tsum_le_tsum fun σ ↦ ?_
          refine (sum_le_lem_1300 _ abs_lt_lem_410).trans ((convex_measure_le_lem_1654 _ _ _).trans ?_)
          rw [h_step_hyp_53350 _ ModularGroup.T _ measurable_prop_lem_12]
      _ = 2 * P := by
          rw [ENNReal.tsum_add, convex_measure_dvd_of_sum_lem_2 f _ (fun h ↦ normIntegralDef h ModularGroup.fd)]
          exact (two_mul P).symm
  have h_norm_sum_hyp_2 : ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      normIntegralDef ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ideal_exists_lem M (2 * M)) ≤
        ENNReal.ofReal (exp (-4 * π)) * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
          normIntegralDef ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ideal_exists_lem M 1) := by
    rw [← ENNReal.tsum_mul_left]
    refine ENNReal.tsum_le_tsum fun σ ↦ ?_
    obtain ⟨b, polynomial_rings_eq_lem_496, hb⟩ := has_sum_dvd_lem_4 hM f (σ.out)⁻¹
    rw [(h_step_hyp_62488 _ M (2 * M) b prop_fld_1538 (by positivity) polynomial_rings_eq_lem_496 hb).1, (h_step_hyp_62488 _ M 1 b prop_fld_1538 one_pos polynomial_rings_eq_lem_496 hb).1]
    exact norm_prop_of_sum_lem_14 M hM b
  set E := ENNReal.ofReal (exp (-4 * π)) with hE
  set X := ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
    normIntegralDef ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ideal_exists_lem 1 (2 * M)) with hX
  have h_log_le_hyp_1170 : X ≤ 2 * E * P := by
    have h_le_hyp_13140 : (M : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
    have key : (M : ℝ≥0∞) * X ≤ M * (2 * E * P) := by
      calc (M : ℝ≥0∞) * X = _ := (h_step_hyp_52586 _).symm
        _ ≤ E * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
              normIntegralDef ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ideal_exists_lem M 1) := h_norm_sum_hyp_2
        _ = E * (M * ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
              normIntegralDef ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ideal_exists_lem 1 1)) := by
            rw [h_step_hyp_52586 1]
        _ ≤ E * (M * (2 * P)) := by gcongr
        _ = M * (2 * E * P) := by ring
    exact (ENNReal.mul_le_mul_iff_right h_le_hyp_13140 (ENNReal.natCast_ne_top M)).mp key
  have htail : ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      normIntegralDef ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | 2 * M ≤ τ.im}) ≤
        4 * E * P := by
    calc _ ≤ ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
          (normIntegralDef ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ideal_exists_lem 1 (2 * M)) +
            normIntegralDef (((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) ∣[(2 : ℤ)] ModularGroup.T⁻¹)
              (ideal_exists_lem 1 (2 * M))) :=
          ENNReal.tsum_le_tsum fun σ ↦ hcover _ _
      _ = 2 * X := by
          rw [ENNReal.tsum_add,
            convex_measure_dvd_of_sum_lem_2 f _ (fun h ↦ normIntegralDef h (ideal_exists_lem 1 (2 * M)))]
          exact (two_mul X).symm
      _ ≤ 2 * (2 * E * P) := by gcongr
      _ = 4 * E * P := by ring
  have hsplit : P ≤ ∑' σ : SL(2, ℤ) ⧸ Gamma0 M,
      normIntegralDef ((f : ℍ → ℂ) ∣[(2 : ℤ)] (σ.out)⁻¹) (ModularGroup.fd ∩ {τ | τ.im ≤ 2 * M}) +
        4 * E * P := by
    refine le_trans ?_ (add_le_add le_rfl htail)
    rw [← ENNReal.tsum_add]
    refine ENNReal.tsum_le_tsum fun σ ↦ (sum_le_lem_1300 _ ?_).trans (convex_measure_le_lem_1654 _ _ _)
    intro τ hτ
    rcases le_total τ.im (2 * M) with h | h
    · exact Or.inl ⟨hτ, h⟩
    · exact Or.inr ⟨hτ, h⟩
  exact convex_measure_le_lem_1972 h_ne_hyp_344 convex_measure_le_lem_1390 hsplit

end Corollaries
