module

public import Proofs.ArtinGalois.ArtinDedekindLSeriesArtinGalois328
public import Proofs.ArtinGalois.ArtinGaloisNs736Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs736ArtinGalois1478
public import Proofs.ArtinGalois.ArtinGaloisNs2576ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs736ArtinGalois3100
public import Proofs.ArtinGalois.ArtinGaloisNs736SumLe436

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem sqrt_prop_lem_2 : ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m q : ℕ) [NeZero q] (a : ConvexMeasureNs884 L) (X : towerBound → convexMeasureDef_696 E.w.D q), E.ArtinGaloisNs1154 m a q → MatrixLinearNs1134 X →
      PolynomialRingsNs1660 E.w.toExt (Real.sqrt E.sc.T) (E.sc.T ^ 3)⁻¹ (E.ℛ.matrix_linear_exists_lem_470 a q X) :=
  ArtinDedekindLSeries.ArtinGaloisNs736.sqrt_prop_lem_2

theorem card_le_lem_46 : ∀ κ : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ν μ : Type} [Fintype ν] [DecidableEq ν] [Fintype μ] [DecidableEq μ] (m : ℕ) (a : ν → ConvexMeasureNs884 L)
      (q : ν → ℕ) [∀ i, NeZero (q i)] (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)) (Γ : μ → Type) [∀ j, Fintype (Γ j)]
      (Y : ∀ j, towerBound → Γ j) (s : ν → ℝ≥0) (t : μ → ℝ≥0), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (Fintype.card μ : ℝ) ≤ E.Z ^ κ → (∀ i, E.ArtinGaloisNs1154 m (a i) (q i)) → (∀ i, MatrixLinearNs1134 (X i)) → (∀ j, MatrixLinearNs1134 (Y j)) →
      (∀ j, Real.log (Fintype.card (Γ j)) ≤ E.Z ^ κ) → (∀ i, s i ≤ 1) → (∀ j, t j ≤ 1) →
      E.CoreArithmeticNs236 ((core_arithmetic_prop_lem_1546 Finset.univ fun i => s i • E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)) ⊞₂
        core_arithmetic_prop_lem_1546 Finset.univ fun j => t j • IsMvpolyPolyIdealEqZeroPred12 E.w.W (Y j)) :=
  ArtinDedekindLSeries.ArtinGaloisNs736.card_le_lem_46

theorem card_le_lem_1134 : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → ConvexMeasureNs884 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.ArtinGaloisNs1154 m (a i) (q i)) →
      E.IsArtinGaloisPropPred54 X →
      dist (E.S.zmodZmodDef (E.artinGaloisDef_332 a q X)) (core_arithmetic_prop_lem_1546 Finset.univ fun i => E.core_arithmetic_le_lem_14 (a i) (q i) (X i)) ≤ (E.Z ^ k)⁻¹ :=
  ArtinDedekindLSeries.ArtinGaloisNs736.card_le_lem_1134

theorem sum_eq_zero_of_card_lem : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m : ℕ) (a : ν → ConvexMeasureNs884 L) (q : ν → ℕ) [∀ i, NeZero (q i)]
      (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ → (∀ i, E.ArtinGaloisNs1154 m (a i) (q i)) →
      E.IsArtinGaloisPropPred54 X → ∀ n : E.S.X, E.S.convex_measure_eq_lem_7024 n = 0 → dist n Chain2.o ≤ E.A * E.sc.T →
        ∑ i, E.S.b (E.ℛ.matrix_linear_exists_lem_470 (a i) (q i) (X i)) n - E.A * (E.Z ^ k)⁻¹ ≤ E.S.b (E.artinGaloisDef_332 a q X) n :=
  ArtinDedekindLSeries.ArtinGaloisNs736.sum_eq_zero_of_card_lem

theorem ideal_exists_lem : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m q : ℕ) [NeZero q] (a : ConvexMeasureNs884 L) (X : towerBound → convexMeasureDef_696 E.w.D q) {Γ : Type} [Fintype Γ] (T' : towerBound → Γ)
      (z v : E.w.W.M.F), E.ArtinGaloisNs1154 m a q → MatrixLinearNs1134 (fun ω => (X ω, T' ω)) → ConvexMeasureConeNs2 T' z → ConvexMeasureConeNs2 T' v → E.CoreArithmeticNs236 z →
      E.CoreArithmeticNs236 v → tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 a q X ⊞₂ z)) (E.S.zmodZmodDef v) ≤ tensorLiouvilleDef_126 (E.S.zmodZmodDef z) (E.S.zmodZmodDef v) + (E.Z ^ k)⁻¹ :=
  ArtinDedekindLSeries.ArtinGaloisNs736.ideal_exists_lem

theorem sqrt_eq_zero_lem : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m q : ℕ) [NeZero q] (a : ConvexMeasureNs884 L) (X : towerBound → convexMeasureDef_696 E.w.D q) {Γ : Type} [Fintype Γ] (T' : towerBound → Γ)
      (z : E.w.W.M.F) (v : E.S.R.F), E.ArtinGaloisNs1154 m a q → MatrixLinearNs1134 (fun ω => (X ω, T' ω)) → ConvexMeasureConeNs2 T' z → ConvexMeasureConeNs2 T' v →
      z.integrable_integral_eq_of_tendsto_lem = 0 → norm_integral_eq_of_measurable_lem z ≤ E.Z ^ κ → PolynomialRingsNs1660 E.w.toExt (E.Z ^ κ * Real.sqrt E.sc.T) (E.sc.T ^ 2)⁻¹ z →
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 a q X ⊞₂ z)) v ≤ tensorLiouvilleDef_126 (E.S.zmodZmodDef z) v + norm_integral_eq_of_measurable_lem v * (E.Z ^ k)⁻¹ :=
  ArtinDedekindLSeries.ArtinGaloisNs736.sqrt_eq_zero_lem

theorem card_le_lem_912 : ∀ κ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ν : Type} [Fintype ν] [DecidableEq ν] (m r : ℕ) (a : ν → ConvexMeasureNs884 L) (q q' : ν → ℕ)
      [∀ i, NeZero (q i)] [∀ i, NeZero (q' i)] (X : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q i))
      (X' : ∀ i, towerBound → convexMeasureDef_696 E.w.D (q' i)), (Fintype.card ν : ℝ) ≤ E.Z ^ κ →
      (∀ i, E.ArtinGaloisNs1154 m (a i) (q i)) → (∀ i, E.ArtinGaloisNs1154 m (a i) (q' i)) → (∀ i, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (a i)) →
      (∀ i, E.SchemesCurvesNs40 m r (q i)) → (∀ i, E.SchemesCurvesNs40 m r (q' i)) → E.IsArtinGaloisPropPred54 X → E.IsArtinGaloisPropPred54 X' →
      (∀ i, card_abs_prod_le_lem (fun o => E.tensor_liouville_le_lem_2 r (X i) o ≠ E.tensor_liouville_le_lem_2 r (X' i) o) ≤ E.sc.τ / 8) →
      dist (E.S.zmodZmodDef (E.artinGaloisDef_332 a q X)) (E.S.zmodZmodDef (E.artinGaloisDef_332 a q' X')) ≤ (E.Z ^ k)⁻¹ :=
  ArtinDedekindLSeries.ArtinGaloisNs736.card_le_lem_912

theorem ArtinGaloisNs1166.mono {E : SchemesCurvesNs564 L} {m m' r r' : ℕ} {δ δ' : ℝ} {a : ConvexMeasureNs884 L} (hm : m ≤ m') (hr : r ≤ r')
    (hδ : δ ≤ δ') (h : E.ArtinGaloisNs1166 m r δ a) : E.ArtinGaloisNs1166 m' r' δ' a := by
  have hY : (1 : ℝ) ≤ E.sc.Y := by
    have coeff_ne_zero_of_val_lem : E.sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have h1 := E.sc.ω.artin_galois_eq_of_sum_lem_26
      rw [hS, Finset.sum_empty] at h1
      exact zero_ne_one h1
    obtain ⟨P, hP⟩ := coeff_ne_zero_of_val_lem
    have h7 : (7 : ℝ) ≤ ((P : ℕ) : ℝ) := by exact_mod_cast E.sc.ω.prop_fld_2172 P hP
    linarith [(E.sc.computable_exists_lem_38 P hP).2]
  have hP1 : 1 ≤ E.P := E.p.1.P.prop.one_lt.le
  have h_step_hyp_57970 : ∀ q, E.SchemesCurvesNs40 m' r' q → E.SchemesCurvesNs40 m r q := by
    rintro q ⟨h1, h2, h3⟩
    refine ⟨le_trans ?_ h1, le_trans ?_ h2, h3⟩
    · exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hY hm) (by positivity)
    · exact Nat.mul_le_mul (Nat.pow_le_pow_right hP1 hr) le_rfl
  have hres : ∀ {q : ℕ} (X : towerBound → convexMeasureDef_696 E.w.D q) (o : towerBound),
      E.tensor_liouville_le_lem_2 r X o = fun j => ZMod.castHom (pow_dvd_pow E.P hr) (ZMod (E.P ^ r)) (E.tensor_liouville_le_lem_2 r' X o j) := by
    intro q X o
    funext j
    simp [SchemesCurvesNs564.tensor_liouville_le_lem_2, zmodDef_370]
  intro q q' _ _ X X' hq hq' hX hX' hpr
  refine le_trans ?_ hδ
  refine h q q' X X' (h_step_hyp_57970 q hq) (h_step_hyp_57970 q' hq') hX hX' (le_trans ?_ hpr)
  unfold card_abs_prod_le_lem
  refine measureReal_mono (fun o ho => ?_) (measure_ne_top _ _)
  simp only [Set.mem_setOf_eq] at ho ⊢
  intro heq
  apply ho
  rw [hres X o, hres X' o, heq]

end ArtinDedekindLSeries.SchemesCurvesNs564

end
