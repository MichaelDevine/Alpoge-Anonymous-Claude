module

public import Proofs.ArtinGalois.ArtinGaloisNs1414ArtinGalois458
public import Proofs.ArtinGalois.ArtinGaloisNs2084ArtinGaloisMem
public import Proofs.ArtinGalois.ArtinGaloisNs2084Abs422

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_450 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs3050, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : towerBound → convexMeasureDef_696 E.w.D F.q,
      MatrixLinearNs1134 (fun ω => (X₀ ω, fun k => F.CombinatoricsGraphNs270 k ω)) →
      E.S.b (E.ℛ.matrix_linear_exists_lem_470 F.y F.q X₀) (E.artinGaloisDef_548 (E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q X₀)) + E.S.b F.artinGaloisDef_1116 (E.artinGaloisDef_548 (artinGaloisDef_458 F)) -
          E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b (artinGaloisDef_226 F X₀) (E.artinGaloisDef_548 (E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q X₀ ⊞₂ artinGaloisDef_458 F)) := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := ArtinGaloisNs2084.artin_galois_mem_lem_1066 hH κ
  obtain ⟨c₂, h₂⟩ := ArtinGaloisNs2084.artin_galois_le_lem_982 hH κ
  refine ⟨max (max c₁ c₂) (k + 2), fun E hE F hM X₀ hU => ?_⟩
  obtain ⟨h_step_hyp_306, hap⟩ := h₁ E (hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))) F hM X₀ hU
  obtain ⟨hz, hw, hd⟩ := h₂ E (hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))) F hM X₀ hU
  set y := E.ℛ.matrix_linear_exists_lem_470 F.y F.q X₀ with hy
  set u := E.ℛ.matrix_linear_exists_lem_470 F.deriv_coeff_abs_mem_lem F.q X₀ with hu
  have h_step_hyp_48226 : CoreArithmeticNs1634 E.w.toExt {y} {F.artinGaloisDef_1116} := by
    obtain ⟨g, I, I', hI, hA, hB⟩ := hap
    exact ⟨g, I, I', hI, fun v core_arithmetic_eq_lem_15176 => hA v (by rw [Set.mem_singleton_iff.1 core_arithmetic_eq_lem_15176]; exact Set.mem_insert _ _),
      fun v core_arithmetic_eq_lem_15176 => hB v (by rw [Set.mem_singleton_iff.1 core_arithmetic_eq_lem_15176]; exact Set.mem_insert _ _)⟩
  have h_step_hyp_63448 : CoreArithmeticNs1634 E.w.toExt {u} {F.artinGaloisDef_1116, artinGaloisDef_458 F} := by
    obtain ⟨g, I, I', hI, hA, hB⟩ := hap
    exact ⟨g, I, I', hI, fun v core_arithmetic_eq_lem_15176 => hA v (by
      rw [Set.mem_singleton_iff.1 core_arithmetic_eq_lem_15176]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)), hB⟩
  have hvol : E.S.convex_measure_eq_lem_7024 (E.artinGaloisDef_548 (u ⊞₂ artinGaloisDef_458 F)) = 0 := (E.S.norm_iff_lem.abs_eq_zero_lem_218 (E.A • (u ⊞₂ artinGaloisDef_458 F)) (E.A • (u ⊞₂ artinGaloisDef_458 F))).2.1
  have hsup : E.S.b y (E.artinGaloisDef_548 (u ⊞₂ artinGaloisDef_458 F)) + E.S.b F.artinGaloisDef_1116 (E.artinGaloisDef_548 (u ⊞₂ artinGaloisDef_458 F)) - E.A * E.γ ≤
      E.S.b (y ⊞₂ F.artinGaloisDef_1116) (E.artinGaloisDef_548 (u ⊞₂ artinGaloisDef_458 F)) :=
    E.indep.sup y u h_step_hyp_306 F.artinGaloisDef_1116 hz h_step_hyp_48226 _ hvol hd
  have h_step_hyp_55990 : |E.S.b y (E.artinGaloisDef_548 (u ⊞₂ artinGaloisDef_458 F)) - E.S.b y (E.artinGaloisDef_548 u)| ≤ E.A * E.γ :=
    E.indep.coreArithmeticDef_1080 y u h_step_hyp_306 F.artinGaloisDef_1116 (artinGaloisDef_458 F) hz hw hap
  have h_step_hyp_35236 : |E.S.b F.artinGaloisDef_1116 (E.artinGaloisDef_548 (u ⊞₂ artinGaloisDef_458 F)) - E.S.b F.artinGaloisDef_1116 (E.artinGaloisDef_548 (artinGaloisDef_458 F))| ≤ E.A * E.γ :=
    E.indep.drop y u h_step_hyp_306 F.artinGaloisDef_1116 (artinGaloisDef_458 F) hz hw h_step_hyp_63448
  obtain ⟨-, hZc, hγ⟩ := hE
  have h_le_hyp_9648 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have val_fld_588 : (1 : ℝ) ≤ E.Z := by linarith
  have h_diff_hyp : (0 : ℝ) < E.Z := by linarith
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have hβ : 0 < E.g.β := E.g.val_fld_5168
  have hc : k + 2 ≤ max (max c₁ c₂) (k + 2) := le_max_right _ _
  have hγ' : E.γ ≤ (E.Z ^ (k + 2))⁻¹ := by
    refine hγ.trans (inv_anti₀ (by positivity) ?_)
    calc E.Z ^ (k + 2) ≤ E.Z ^ max (max c₁ c₂) (k + 2) := pow_le_pow_right₀ val_fld_588 hc
      _ ≤ E.sc.T := hZc
      _ ≤ E.sc.T ^ max (max c₁ c₂) (k + 2) := le_self_pow₀ val_fld_5822 (by omega)
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    unfold SchemesCurvesNs564.A; exact Real.coe_toNNReal _ (by positivity)
  have he : E.Z * (E.Z ^ (k + 2))⁻¹ = (E.Z ^ k)⁻¹ * E.Z⁻¹ := by
    field_simp
    ring
  have h_step_hyp_14122 : 3 * E.Z⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one h_diff_hyp]; linarith
  have hpos : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by positivity
  have h_sum_hyp_8 : 3 * ((E.A : ℝ) * E.γ) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    rw [hA]
    calc 3 * (E.g.β * E.Z * E.γ) ≤ 3 * (E.g.β * E.Z * (E.Z ^ (k + 2))⁻¹) := by gcongr
      _ = E.g.β * (E.Z ^ k)⁻¹ * (3 * E.Z⁻¹) := by rw [mul_assoc E.g.β, he]; ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_of_le_one_right hpos h_step_hyp_14122
  have h₁' := (abs_le.1 h_step_hyp_55990).1
  have h₂' := (abs_le.1 h_step_hyp_35236).1
  show E.S.b y (E.artinGaloisDef_548 u) + E.S.b F.artinGaloisDef_1116 (E.artinGaloisDef_548 (artinGaloisDef_458 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤
    E.S.b (y ⊞₂ F.artinGaloisDef_1116) (E.artinGaloisDef_548 (u ⊞₂ artinGaloisDef_458 F))
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1414

end
