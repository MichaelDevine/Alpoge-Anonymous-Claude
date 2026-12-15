module

public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart7
public import Proofs.ArtinGalois.SchemesCurvesNs564CardLe1202
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois1148Part2
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart17
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois1148

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem convex_measure_eq_lem_1400 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m m' r q : ℕ) [NeZero q] (σ α : ℕ → ℝ) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (v : ConvexMeasureNs1294 L) (X : towerBound → convexMeasureDef_696 E.w.D q),
      1 ≤ m → m ≤ m' → r ≤ m' → (m' : ℝ) ≤ E.Z → m' ≤ E.sc.n → i < E.CoreArithmeticNs2718 →
      Antitone σ → (∀ j, σ j ≤ E.g.β * E.Z) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j, r ≤ j → α j = 0) → (∀ j, α j ≤ σ j) →
      (∀ j, α j - α (j + 1) = 0 ∨ (E.g.β / E.sc.T ≤ α j - α (j + 1) ∧ α j - α (j + 1) ≤ E.expDef_24 i)) →
      E.ArtinGaloisNs1154 m (E.convex_measure_ne_zero_lem_166 v) q → E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 v) → E.SchemesCurvesNs40 m r q →
      (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → MatrixLinearNs1134 X →
      E.artinGaloisDef_610 * ∑ j ∈ Finset.range r, α j * (v τ i j : ℝ) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 v) q X) (E.S.nu_2 (E.prodDef_2 σ r X)) := by
  intro k
  obtain ⟨c0, h0⟩ := artin_galois_le_lem_1372 hH k
  obtain ⟨linear_recurrence_eq_lem_500, c2, h2⟩ := artin_galois_le_lem_1740 hH (k + 3)
  obtain ⟨linear_recurrence_eq_lem_320, matrix_linear_eq_lem_12938, h3⟩ := artin_galois_le_lem_1190 hH (k + 3)
  obtain ⟨linear_recurrence_eq_lem_844, combinatoricsGraphDef_634, h4⟩ := artin_galois_le_lem_2346 hH (k + 3)
  obtain ⟨linear_recurrence_eq_lem_372, combinatoricsGraphDef_290, h5⟩ := artin_galois_le_lem_2742 hH (k + 3)
  refine ⟨max (max linear_recurrence_eq_lem_500 linear_recurrence_eq_lem_320) (max linear_recurrence_eq_lem_844 linear_recurrence_eq_lem_372), max (max c0 (max c2 matrix_linear_eq_lem_12938)) (max combinatoricsGraphDef_634 combinatoricsGraphDef_290), ?_⟩
  intro E hE m m' r q _ σ α τ i v X hm hmm hrm h_mem_hyp_2948 hmn hi hσ h_step_hyp_20204 h_le_hyp_11494 hα0 h_le_hyp_12688 h_step_hyp_48000 h_eq_hyp_5914 h_mem_hyp_2456 h_step_hyp_57970 hq hX
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h_diff_hyp : 0 < E.Z := by linarith
  have h_step_hyp_632 : ∀ {m r : ℕ} {a : ConvexMeasureNs884 L} {δ δ' : ℝ}, δ ≤ δ' → E.ArtinGaloisNs1166 m r δ a → E.ArtinGaloisNs1166 m r δ' a := by
    intro m r a δ δ' hδ h q q' _ _ X X' h1 h2 h3 h4 h5
    exact (h q q' X X' h1 h2 h3 h4 h5).trans hδ
  have polynomial_rings_eventually_lem_74 : ∀ {a b : ℕ}, a ≤ b → (E.Z ^ b)⁻¹ ≤ (E.Z ^ a)⁻¹ := fun hab =>
    inv_anti₀ (by positivity) (pow_le_pow_right₀ (by linarith) hab)
  have hk : 4 * (E.g.β * (E.Z ^ (k + 3))⁻¹) ≤ E.g.β * (E.Z ^ (k + 1))⁻¹ := by
    have hβ := E.g.val_fld_5168
    have e : (E.Z ^ (k + 3))⁻¹ = (E.Z ^ (k + 1))⁻¹ * (E.Z ^ 2)⁻¹ := by
      rw [← mul_inv, ← pow_add]
    have h2' : (E.Z ^ 2)⁻¹ ≤ 1 / 4 := by
      rw [inv_le_comm₀ (by positivity) (by norm_num)]
      norm_num
      nlinarith
    have h_eq_hyp_8490 : 0 < E.g.β * (E.Z ^ (k + 1))⁻¹ := by positivity
    rw [e]
    calc 4 * (E.g.β * ((E.Z ^ (k + 1))⁻¹ * (E.Z ^ 2)⁻¹))
        = 4 * (E.Z ^ 2)⁻¹ * (E.g.β * (E.Z ^ (k + 1))⁻¹) := by ring
      _ ≤ 1 * (E.g.β * (E.Z ^ (k + 1))⁻¹) := by gcongr; linarith
      _ = E.g.β * (E.Z ^ (k + 1))⁻¹ := one_mul _
  refine h0 E (hE.mono (le_max_of_le_left (le_max_left _ _))) _ ?_ m m' r q σ α τ i v X hm hmm hrm h_mem_hyp_2948 hmn
    hi hσ h_step_hyp_20204 h_le_hyp_11494 hα0 h_le_hyp_12688 h_step_hyp_48000 h_eq_hyp_5914 h_mem_hyp_2456 h_step_hyp_57970 hq hX
  intro F hF
  have e2 := h2 E (hE.mono (le_max_of_le_left (le_max_of_le_right (le_max_left _ _)))) F
    (h_step_hyp_632 (polynomial_rings_eventually_lem_74 (le_max_of_le_left (le_max_left _ _))) hF)
  have matrix_linear_eq_lem_9940 := h3 E (hE.mono (le_max_of_le_left (le_max_of_le_right (le_max_right _ _)))) F
    (h_step_hyp_632 (polynomial_rings_eventually_lem_74 (le_max_of_le_left (le_max_right _ _))) hF)
  have matrix_linear_eq_lem_662 := h4 E (hE.mono (le_max_of_le_right (le_max_left _ _))) F
    (h_step_hyp_632 (polynomial_rings_eventually_lem_74 (le_max_of_le_right (le_max_left _ _))) hF)
  have matrix_linear_eq_lem_8308 := h5 E (hE.mono (le_max_of_le_right (le_max_right _ _))) F
    (h_step_hyp_632 (polynomial_rings_eventually_lem_74 (le_max_of_le_right (le_max_right _ _))) hF)
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564

end
