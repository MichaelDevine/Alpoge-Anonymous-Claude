module
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisNe
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart10
public import Proofs.ArtinGalois.ArtinGaloisNs2950ArtinGalois1966

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3106
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem matrix_linear_eq_zero_lem_1342 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c → ∀ F : E.ArtinGaloisNs3050,
    (F.M : ℝ) ≤ E.Z ^ κ → ∀ W : Option (Fin F.M) → towerBound → convexMeasureDef_696 E.w.D E.top, E.IsArtinGaloisPropPred54 W →
    (∀ i, card_abs_prod_le_lem (fun ω => E.tensor_liouville_le_lem_2 (2 * F.r) (W i) ω ≠ E.matrixDef_884 (IsMatrixNePred2 (Fin F.M)) (2 * F.r) F.IsAbsLePred26 i ω) ≤
      E.sc.τ / 16) →
    ∀ (a₀ a₁ : ConvexMeasureNs884 L) (w : Fin F.M → ℝ≥0), ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m a₀ → ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m a₁ →
      (∀ τ j μ, a₀ τ j μ ≤ F.s τ j μ) → (∀ τ j μ, a₁ τ j μ ≤ F.s τ j μ) → w ≤ 1 →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 a₀ F.q F.X ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun k => E.ℛ.matrix_linear_exists_lem_470 a₁ F.q₁ (F.CombinatoricsGraphNs270 k)))
        (E.S.zmodZmodDef (E.artinGaloisDef_332 (fun i : Option (Fin F.M) => i.elim 0 fun j => w j • F.c) (fun _ => E.top) W)) ≤
        (E.Z ^ k)⁻¹ := by
  intro κ k
  obtain ⟨c₁, h₁⟩ := matrix_card_le_lem_36 hH (κ + 1) k
  obtain ⟨c₂, h₂⟩ := artin_galois_le_lem_2484 (L := L)
  obtain ⟨c₃, h₃⟩ := artin_galois_le_lem_1000 (L := L)
  refine ⟨max c₁ (max c₂ c₃), fun E hE F hM W hW hres a₀ a₁ w ha₀ ha₁ h_le_hyp_92 hle₁ hw => ?_⟩
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_max_left _ _)
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (le_max_of_le_right (le_max_left _ _))
  have h_eq_hyp_5152 : E.ConvexMeasureSitesNs2 c₃ := hE.mono (le_max_of_le_right (le_max_right _ _))
  obtain ⟨h_eq_hyp_5914, h_step_hyp_57970, -, -⟩ := h₂ E h_step_hyp_29610 F
  obtain ⟨polyCoeffSumDef_2, h_eventually_hyp_104, primeSpectrumIdealPrimeDef, hts', h_le_hyp_7034, hfm, hgm⟩ := h₃ E h_eq_hyp_5152 F
  have h_step_hyp_52022 : E.ArtinGaloisNs1154 F.m F.y F.q := h_eq_hyp_5914 F.y (by simp) F.q (by simp)
  have h_step_hyp_7472 : E.ArtinGaloisNs1154 F.m F.y F.q₁ := h_eq_hyp_5914 F.y (by simp) F.q₁ (by simp)
  have h_step_hyp_11156 : E.ArtinGaloisNs1154 F.m F.c E.top := h_eq_hyp_5914 F.c (by simp) E.top (by simp)
  let a : Option (Fin F.M) → ConvexMeasureNs884 L := fun i => i.elim a₀ fun _ => a₁
  let cc : Option (Fin F.M) → ConvexMeasureNs884 L := fun i => i.elim 0 fun j => w j • F.c
  have matrix_eq_lem_2288 : ∀ i, E.ArtinGaloisNs1154 F.m (a i) (F.artinGaloisDef_686 i) := by
    intro i
    cases i with
    | none =>
      unfold SchemesCurvesNs564.ArtinGaloisNs1154
      exact ⟨h_step_hyp_52022.1, h_step_hyp_52022.2.1, h_step_hyp_52022.2.2.1, ha₀, h_step_hyp_52022.2.2.2.2⟩
    | some _ =>
      unfold SchemesCurvesNs564.ArtinGaloisNs1154
      exact ⟨h_step_hyp_7472.1, h_step_hyp_7472.2.1, h_step_hyp_7472.2.2.1, ha₁, h_step_hyp_7472.2.2.2.2⟩
  have hfc : ∀ i, E.ArtinGaloisNs1154 F.m (cc i) E.top := by
    intro i
    cases i with
    | none =>
      have h0 : ((0 : ℝ≥0) • F.c) = 0 := zero_smul _ _
      have hon : ConvexMeasureNs884.ArtinGaloisNs2186 E.g F.m (0 : ConvexMeasureNs884 L) := h0 ▸ matrix_linear_eq_lem_1930 h_step_hyp_11156.2.2.2.1 zero_le_one
      unfold SchemesCurvesNs564.ArtinGaloisNs1154
      exact ⟨h_step_hyp_11156.1, h_step_hyp_11156.2.1, h_step_hyp_11156.2.2.1, hon, h_step_hyp_11156.2.2.2.2⟩
    | some j =>
      unfold SchemesCurvesNs564.ArtinGaloisNs1154
      exact ⟨h_step_hyp_11156.1, h_step_hyp_11156.2.1, h_step_hyp_11156.2.2.1, matrix_linear_eq_lem_1930 h_step_hyp_11156.2.2.2.1 (hw j), h_step_hyp_11156.2.2.2.2⟩
  have hac : ∀ i τ j μ', a i τ j μ' ≤ E.IsSubmoduleIffPred F.artinGaloisDef_1350 τ j μ' := by
    intro i τ j μ'
    cases i with
    | none => exact h_le_hyp_92 τ j μ'
    | some _ => exact hle₁ τ j μ'
  have hcc : ∀ i τ j μ', cc i τ j μ' ≤ E.IsSubmoduleIffPred F.IsArtinGaloisNePred20 τ j μ' := by
    intro i τ j' μ'
    cases i with
    | none =>
      show (0 : ℝ≥0) ≤ _
      exact zero_le
    | some j =>
      show w j • F.c τ j' μ' ≤ _
      rw [smul_eq_mul]
      exact (mul_le_of_le_one_left zero_le (hw j)).trans (polyCoeffSumDef_2 τ j' μ')
  have h_step_hyp_46618 : ∀ i, E.SchemesCurvesNs40 F.m (2 * F.r) (F.artinGaloisDef_686 i) := by
    intro i
    cases i with
    | none => exact h_step_hyp_57970 F.q (by simp)
    | some _ => exact h_step_hyp_57970 F.q₁ (by simp)
  have h_step_hyp_23362 : ∀ _ : Option (Fin F.M), E.SchemesCurvesNs40 F.m (2 * F.r) E.top := fun _ => h_step_hyp_57970 E.top (by simp)
  have matrix_eq_zero_lem_168 : E.IsArtinGaloisPropPred54 F.IsAbsLePred26 := (artin_galois_prop_lem_638 F).2.2.2
  have hcard : (Fintype.card (Option (Fin F.M)) : ℝ) ≤ E.Z ^ (κ + 1) := by
    rw [Fintype.card_option, Fintype.card_fin, pow_succ]
    have IsConvexMeasureExistsPred82 := E.prop_fld_1142
    have hM1 : (1 : ℝ) ≤ F.M := by exact_mod_cast F.convex_measure_le_lem_1730
    have h_sqrt_le_hyp_14 : (0 : ℝ) ≤ E.Z ^ κ := le_trans (by positivity) hM
    have := mul_le_mul_of_nonneg_left IsConvexMeasureExistsPred82 h_sqrt_le_hyp_14
    push_cast
    linarith
  have hX' := convex_measure_iff_lem_316.1 matrix_eq_zero_lem_168
  have hxo : ∀ i, ConvexMeasureConeNs14 (E.ℛ.matrix_linear_exists_lem_470 (a i) (F.artinGaloisDef_686 i) (F.IsAbsLePred26 i)) ∧ ConvexMeasureConeNs2 (F.IsAbsLePred26 i) (E.ℛ.matrix_linear_exists_lem_470 (a i) (F.artinGaloisDef_686 i) (F.IsAbsLePred26 i)) := by
    intro i
    have hT : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m (a i) :=
      ⟨(matrix_eq_lem_2288 i).1, (matrix_eq_lem_2288 i).2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, (matrix_eq_lem_2288 i).2.2.2.1⟩
    exact ⟨E.ℛ.coreArithmeticDef_824 (F.IsAbsLePred26 i) hT (matrix_eq_lem_2288 i).2.2.2.2 (hX'.1 i), E.ℛ.fix (F.IsAbsLePred26 i) hT (matrix_eq_lem_2288 i).2.2.2.2 (hX'.1 i)⟩
  have hsum : E.artinGaloisDef_332 a F.artinGaloisDef_686 F.IsAbsLePred26 =
      E.ℛ.matrix_linear_exists_lem_470 a₀ F.q F.X ⊞₂ core_arithmetic_prop_lem_1546 Finset.univ fun k => E.ℛ.matrix_linear_exists_lem_470 a₁ F.q₁ (F.CombinatoricsGraphNs270 k) :=
    ArtinGaloisNs2950.artin_galois_eq_lem_3760 matrix_eq_zero_lem_168 (fun i => E.ℛ.matrix_linear_exists_lem_470 (a i) (F.artinGaloisDef_686 i) (F.IsAbsLePred26 i)) (fun i => (hxo i).1)
      (fun i => (hxo i).2)
  have key := h₁ E h_step_hyp_23638 F.m (2 * F.r) F.artinGaloisDef_1350 F.IsArtinGaloisNePred20 a cc (IsMatrixNePred2 (Fin F.M)) F.artinGaloisDef_686 (fun _ => E.top) F.IsAbsLePred26 W
    (Or.inr rfl) hcard F.prop_fld_1336 F.prop_fld_72 F.m_le_n hfm hgm h_eventually_hyp_104 h_le_hyp_7034 primeSpectrumIdealPrimeDef hts' matrix_eq_lem_2288 hfc hac hcc h_step_hyp_46618 h_step_hyp_23362
    matrix_eq_zero_lem_168 hW hres
  rw [hsum] at key
  exact key

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs3106

end
