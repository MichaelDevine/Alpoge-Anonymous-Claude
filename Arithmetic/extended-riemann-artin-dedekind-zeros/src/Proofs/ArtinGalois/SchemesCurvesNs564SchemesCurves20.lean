module

public import Proofs.ArtinGalois.SchemesCurvesNs564Prod2
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGaloisLePart5

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem schemes_curves_prop_lem_20 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r q : ℕ) [NeZero q] (σ : ℕ → ℝ) (τ : L ≃ₐ[ℚ] L) (i f : ℕ) (X : towerBound → convexMeasureDef_696 E.w.D q),
      1 ≤ m → r ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n →
      Antitone σ → (∀ j, σ j ≤ E.A) → (∀ j, r ≤ j → σ j = 0) →
      (∀ j < r, σ j - σ (j + 1) = 0 ∨ E.g.β / E.sc.T ≤ σ j - σ (j + 1)) → (∀ j, σ j - σ (j + 1) ≤ E.expDef_24 (E.CoreArithmeticNs2718 - E.m₁)) → i + E.m₁ < E.CoreArithmeticNs2718 → f ≤ r →
      ConvexMeasureNs1540 E.w E.sc m q → E.IsArtinGaloisLePred72 m (2 * r) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → MatrixLinearNs1134 X →
      E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (artinGaloisDef_1080 τ i f)) q X) (E.S.nu_2 (E.prodDef_2 σ r X)) -
          (Real.sqrt E.N₁)⁻¹ * norm_integral_eq_of_measurable_lem (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (artinGaloisDef_1080 τ i f)) q X) * norm_integral_eq_of_measurable_lem (E.prodDef_2 σ r X) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (artinGaloisDef_1080 τ i f)) q X)
          (E.S.nu_2 (E.A • E.ℛ.matrix_linear_exists_lem_470 (E.convex_measure_ne_zero_lem_166 (E.IsArtinGaloisLtPred86 σ r (E.IsLogExpLePred8 (τ, i)))) q X)) := by
  intro k
  obtain ⟨c, hc⟩ := sqrt_le_lem_126 hH k
  refine ⟨c, ?_⟩
  intro E hE m r q _ σ τ i f X h1 hr h_mem_hyp_2948 hmn hσ h_step_hyp_31414 h_le_hyp_11494 hst h_step_hyp_29928 hi hf hadm h_step_hyp_57970 hq hX
  have h_le_hyp_814 : 0 < E.Υ := Nat.pos_of_ne_zero (NeZero.ne _)
  have h_le_hyp_4068 : E.Υ ≤ q :=
    calc E.Υ ≤ E.Υ ^ 4 := Nat.le_self_pow (by norm_num) _
      _ ≤ E.P ^ (2 * r) * E.Υ ^ 4 := Nat.le_mul_of_pos_left _ (pow_pos E.p.1.P.prop.pos _)
      _ ≤ q := h_step_hyp_57970.2.1
  haveI : NeZero (q / E.Υ) := ⟨(Nat.div_pos h_le_hyp_4068 h_le_hyp_814).ne'⟩
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  set x : ℝ := E.Z ^ (2 * k + 20) with hx
  have hx1 : 1 ≤ x := one_le_pow₀ (by linarith)
  obtain ⟨CombinatoricsGraphNs270, hXs⟩ := artin_galois_eq_lem_10098 (q₁ := q / E.Υ) X hX ⌈x⌉₊
  have hM1 : 1 ≤ ⌈x⌉₊ := Nat.lt_ceil.mpr (by push_cast; linarith)
  have h_step_hyp_39898 : (⌈x⌉₊ : ℝ) ≤ E.Z ^ (2 * k + 21) := by
    have h_eq_hyp_8490 := Nat.ceil_lt_add_one (by linarith : (0 : ℝ) ≤ x)
    have h2 : E.Z ^ (2 * k + 21) = x * E.Z := by rw [hx, pow_succ]
    rw [h2]
    nlinarith
  let F : E.ArtinGaloisNs3050 :=
    { m := m, r := r, q := q, q₁ := q / E.Υ, M := ⌈x⌉₊, σ := σ, τ := τ, i := i, f := f, X := X, CombinatoricsGraphNs270 := CombinatoricsGraphNs270,
      q₁_eq := rfl, convex_measure_le_lem_1730 := hM1, prop_fld_1336 := h1, r_le := hr, prop_fld_72 := h_mem_hyp_2948, m_le_n := hmn,
      val_fld_1466 := hσ, prop_fld_866 := h_step_hyp_31414, prop_fld_2094 := h_le_hyp_11494, prop_fld_1204 := hst, prop_fld_1526 := h_step_hyp_29928, finrank_lt_of_prime_lem_2 := hi, val_le_lem_24 := hf,
      adm := hadm, side := h_step_hyp_57970, core_arithmetic_eq_lem_5852 := hq, deriv_norm_eventually_lem := hXs }
  exact hc E hE F (Nat.le_ceil x) h_step_hyp_39898

end ArtinDedekindLSeries.SchemesCurvesNs564

end
