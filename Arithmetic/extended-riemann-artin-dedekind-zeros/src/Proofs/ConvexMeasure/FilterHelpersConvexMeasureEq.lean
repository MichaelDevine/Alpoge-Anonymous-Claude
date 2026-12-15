module

public import Proofs.ConvexMeasure.FilterConvexMeasureNs1330
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneTensorLiouville10
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesPointsInj72
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureIffPart4
public import Proofs.ConvexMeasure.Chain2ConeIdealNormIdealPart3
public import Proofs.ConvexMeasure.MatrixLinearNs370ExactAbsIff70Part4
public import Proofs.ConvexMeasure.LiftShadowLogEq14Part2
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureExistsPart16
public import Proofs.ConvexMeasure.MatrixLinearNs370ConvexMeasureEqPart42

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Filter

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188

section Helpers

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

private lemma convex_measure_eq_zero_lem_122 (p : w.A.M.F) : norm_integral_eq_of_measurable_lem p = dist p 0 := by
  rw [← convex_measure_le_lem_3588 (0 : w.A.M.F) p, convex_measure_eq_lem_2438, dist_comm]

private lemma convex_measure_eq_zero_lem_286 : H (IsPrimeLePred116 (∅ : Finset CombinatoricsGraphNs16)) = 0 := by
  unfold H
  have hs : ∀ c : ((n : ↥(∅ : Finset CombinatoricsGraphNs16)) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))),
      (card_abs_prod_le_lem fun ω => IsPrimeLePred116 (∅ : Finset CombinatoricsGraphNs16) ω = c) = 1 := by
    intro c
    have : (fun ω => IsPrimeLePred116 (∅ : Finset CombinatoricsGraphNs16) ω = c) = fun _ => True :=
      funext fun ω => propext ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    rw [this]
    simp [card_abs_prod_le_lem]
  simp [hs]

private lemma log_card_le_lem_100 {Γ : Type} (Z : towerBound → Γ) : ConvexMeasureConeNs2 Z (0 : w.A.M.F) := PlacedTensorLiouville.MatrixLinearNs370.Chain2.zmod_eventually_lem_12 Z

private lemma convex_measure_eq_zero_lem_914 (θ : ℝ≥0) : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (0 : w.A.M.F)) = 0 := by
  have hB : (WittSubspaceNs122.core_arithmetic_le_lem_6 (∅ : Finset CombinatoricsGraphNs16)).Is (IsPrimeLePred116 (∅ : Finset CombinatoricsGraphNs16)) := by
    rw [CombinatoricsGraphNs104.convex_measure_iff_lem_158]
    ext a b
    unfold PlacedTensorLiouville.coreArithmeticDef_826
    exact Iff.rfl
  rw [abs_le_lem_1736 hB (log_card_le_lem_100 _) θ]
  have hneg : norm_integral_eq_of_measurable_lem (convexMeasureDef_424 w.A.toConvexMeasureNs210 (∅ : Finset CombinatoricsGraphNs16)) = 0 := by
    have h2 := (convex_measure_eq_lem_1878 (W := w.A.toConvexMeasureNs210) (∅ : Finset CombinatoricsGraphNs16)).2
    rw [convex_measure_eq_zero_lem_286] at h2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  have hB' : WittSubspaceNs122.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 (WittSubspaceNs122.core_arithmetic_le_lem_6 (∅ : Finset CombinatoricsGraphNs16)) = convexMeasureDef_424 w.A.toConvexMeasureNs210 ∅ := by
    simp [WittSubspaceNs122.mvpoly_poly_eq_lem_14, WittSubspaceNs122.core_arithmetic_le_lem_6]
  refine le_antisymm ?_ (convex_measure_eq_zero_lem_728 _)
  calc norm_integral_eq_of_measurable_lem (absDef_484 (IsPrimeLePred116 ∅) (0 ⊞₂ θ • WittSubspaceNs122.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 (WittSubspaceNs122.core_arithmetic_le_lem_6 ∅)))
      ≤ norm_integral_eq_of_measurable_lem (0 ⊞₂ θ • WittSubspaceNs122.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 (WittSubspaceNs122.core_arithmetic_le_lem_6 (∅ : Finset CombinatoricsGraphNs16))) := Lift.convex_measure_le_lem_3418 _ _
    _ ≤ norm_integral_eq_of_measurable_lem (0 : w.A.M.F) + norm_integral_eq_of_measurable_lem (θ • WittSubspaceNs122.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 (WittSubspaceNs122.core_arithmetic_le_lem_6 (∅ : Finset CombinatoricsGraphNs16))) :=
        PlacedTensorLiouville.MatrixLinearNs370.Chain2.convex_measure_le_lem_1508 _ _
    _ = 0 := by rw [convex_measure_iff_lem_362, convex_measure_eq_lem_6884, hB', hneg]; simp

private lemma convex_measure_le_lem_4114 (θ : ℝ≥0) {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) {u : w.A.M.F} (hu : ConvexMeasureConeNs2 Z u) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ u) ≤ norm_integral_eq_of_measurable_lem u := by
  have h1 := convex_measure_le_lem_2350 (W := w.A.toConvexMeasureNs210) (hu.convex_measure_eq_lem_7594 IsConvexMeasureExistsPred82) ((log_card_le_lem_100 (w := w) Z).convex_measure_eq_lem_7594 IsConvexMeasureExistsPred82) θ
  have h2 := dist_triangle (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ u) (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ 0) 0
  rw [convex_measure_eq_zero_lem_122, convex_measure_eq_zero_lem_122]
  rw [← convex_measure_eq_zero_lem_122 (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ 0), convex_measure_eq_zero_lem_914] at h2
  rw [← convex_measure_eq_zero_lem_122 u] at h1 ⊢
  linarith

private lemma convex_measure_le_lem_108 (R : ℝ) (hR : 0 ≤ R) : ConvexMeasureExactNs (0 : w.A.M.F) R := by
  refine ⟨?_, ?_⟩
  · simp [FilteredRingGrading.convex_measure_ne_zero_lem_168, show -R ≤ 0 by linarith]
  · intro a ha
    simp [FilteredRingGrading.convex_measure_ne_zero_lem_168, show ¬ a ≤ 0 by intro h; linarith]

private lemma abs_le_lem_798 : PolynomialRingsNs52.IsInjNeZeroPred (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

private lemma abs_sum_eq_zero_lem_6 {σ : Type} (s : Finset σ) : core_arithmetic_prop_lem_1546 s (fun _ => (0 : w.A.M.F)) = 0 := by
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldr_cons, ih, convex_measure_eq_lem_2438]

private lemma sum_le_lem_1362 {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 s u) ≤ ∑ i ∈ s, norm_integral_eq_of_measurable_lem (u i) := by
  have h := sum_le_lem_206 s u (fun _ => (0 : w.A.M.F))
  rw [abs_sum_eq_zero_lem_6] at h
  rw [convex_measure_eq_zero_lem_122]
  simpa [← convex_measure_eq_zero_lem_122] using h

private lemma convex_measure_le_lem_3208 {Γ : Type} [Fintype Γ] {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (R : ℕ) (z : Node2 → ConvexMeasureNs1988 w Γ)
    {F : ℝ} (hz : ∀ v (X : towerBound → Γ), MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem ((z v).Y X) ≤ F) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem ((convexMeasureDef_876 ϖ R z).Y X) ≤ 3 * ((4 * F + 2 / ϖ) + 22 / ϖ) := by
  have h1 : PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R fun i => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (z (injAbsDef_2 i)))
      (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R fun _ => PolynomialRingsNs52.mvpoly_poly_eq_lem_20) (4 * F + 2 / ϖ) := by
    refine PolynomialRingsNs52.MatrixLinearExpansionNs.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 abs_le_lem_798 (by norm_num) hϖ R (fun i Y hY => ?_)
    show dist (mvpolyPolyDef_574 (injAbsDef_2 i) • (z (injAbsDef_2 i)).Y Y) 0 ≤ 4 * F
    rw [← convex_measure_eq_zero_lem_122, convex_measure_eq_lem_6884]
    have hc : (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [mvpolyPolyDef_574, injAbsDef_2] <;> norm_num
    have hF := hz (injAbsDef_2 i) Y hY
    have h0 := convex_measure_eq_zero_lem_728 ((z (injAbsDef_2 i)).Y Y)
    nlinarith [NNReal.coe_nonneg (mvpolyPolyDef_574 (injAbsDef_2 i))]
  have h2 : PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R fun _ => (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Γ)) PolynomialRingsNs52.mvpoly_poly_eq_lem_20
      (2 * 0 + 22 / ϖ) := by
    refine PolynomialRingsNs52.convex_measure_eq_of_inj_lem_52 inj_eq_lem_582 abs_le_lem_798 (by norm_num) hϖ PolynomialRingsNs52.mvpoly_poly_eq_lem_20 (fun Y hY => ?_)
    exact ⟨0, convex_measure_le_lem_108 _ (by positivity), by simp [PolynomialRingsNs52.mvpoly_poly_eq_lem_20]⟩
  have e1 := h1 X hX
  have e2 := h2 X hX
  show norm_integral_eq_of_measurable_lem ((3 : ℝ≥0) • (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R _).Y X) ≤ _
  rw [convex_measure_eq_lem_6884, convex_measure_eq_zero_lem_122]
  have matrix_linear_eq_lem_9940 := dist_triangle ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R fun i => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (z (injAbsDef_2 i))).Y X)
    ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R fun _ => (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Γ)).Y X) 0
  have : (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Γ).Y X = 0 := rfl
  rw [this] at e2
  push_cast
  linarith

private lemma convex_measure_eq_lem_1718 {Γ Δ : Type} {X : towerBound → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (fun o => f (X o)) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun a b h => congrArg f (hI h)⟩

private lemma convex_measure_prop_lem_1314 {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : Node2) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem ((convexMeasureDef_10 (w := w) m v T).Y X) ≤ m * √(Real.log (Fintype.card Γ)) := by
  show norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 (Finset.range m) fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (T (X o))) ≤ _
  refine (sum_le_lem_1362 _ _).trans ?_
  have hi : ∀ i, norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (T (X o))) ≤ √(Real.log (Fintype.card Γ)) := by
    intro i
    have hl := convex_measure_eq_lem_1718 hX.1 (fun x => IsConvexMeasureLePred98 v i (T x))
    rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 _), convex_measure_eq_lem_5852 hl]
    apply Real.sqrt_le_sqrt
    rw [← MatrixLinearNs1134.H hX]
    exact log_card_sum_le_lem_82 hX.1 (fun a b h => by simp [h])
  calc ∑ i ∈ Finset.range m, norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (T (X o)))
      ≤ ∑ _i ∈ Finset.range m, √(Real.log (Fintype.card Γ)) := Finset.sum_le_sum fun i _ => hi i
    _ = m * √(Real.log (Fintype.card Γ)) := by simp

private lemma card_le_of_inj_abs_lem {κ m N : ℕ} [NeZero N] (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (hinj : Function.Injective (convexMeasureDef_790 𝓔 N))
    {IsMatrixLinearNePred4 : ℝ} (h_abs_hyp_42 : ∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) (h0 : 0 ≤ IsMatrixLinearNePred4) :
    (Fintype.card (MatrixLinearNs2330 𝓔 N) : ℝ) ≤ (2 * IsMatrixLinearNePred4 + 1) ^ (κ * (m + 1)) := by
  set M : ℤ := ⌊IsMatrixLinearNePred4⌋ with hM
  have hmem : ∀ x α, convexMeasureDef_790 𝓔 N x α ∈ Finset.Icc (-M) M := by
    intro x α
    have h := abs_le.mp (h_abs_hyp_42 x α)
    rw [Finset.mem_Icc]
    constructor
    · have : -(convexMeasureDef_790 𝓔 N x α) ≤ M := Int.le_floor.mpr (by push_cast; linarith)
      linarith
    · exact Int.le_floor.mpr h.2
  let f : MatrixLinearNs2330 𝓔 N → (MatrixLinearNs1586 κ m → ↥(Finset.Icc (-M) M)) := fun x α => ⟨convexMeasureDef_790 𝓔 N x α, hmem x α⟩
  have hf : Function.Injective f := by
    intro x y hxy
    apply hinj
    funext α
    have := congrFun hxy α
    simpa [f] using congrArg Subtype.val this
  have hc := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fun, Fintype.card_coe, Int.card_Icc] at hc
  have prop_fld_1538 : 0 ≤ M := Int.floor_nonneg.mpr h0
  have h_lt_hyp_276 : (M : ℝ) ≤ IsMatrixLinearNePred4 := Int.floor_le IsMatrixLinearNePred4
  have hcard : Fintype.card (MatrixLinearNs1586 κ m) = κ * (m + 1) := by simp [MatrixLinearNs1586]
  rw [hcard] at hc
  calc (Fintype.card (MatrixLinearNs2330 𝓔 N) : ℝ) ≤ (((M + 1 - -M).toNat ^ (κ * (m + 1)) : ℕ) : ℝ) := by exact_mod_cast hc
    _ = ((2 * M + 1 : ℤ) : ℝ) ^ (κ * (m + 1)) := by
        push_cast
        congr 1
        have : (M + 1 - -M).toNat = ((2 * M + 1 : ℤ)).toNat := by ring_nf
        rw [this]
        have h2 : (0 : ℤ) ≤ 2 * M + 1 := by omega
        rw [show (((2 * M + 1).toNat : ℕ) : ℝ) = (((2 * M + 1).toNat : ℤ) : ℝ) by norm_cast,
          Int.toNat_of_nonneg h2]
        push_cast
        ring
    _ ≤ (2 * IsMatrixLinearNePred4 + 1) ^ (κ * (m + 1)) := by
        have h_le_hyp_13140 : (0 : ℝ) ≤ M := by exact_mod_cast prop_fld_1538
        apply pow_le_pow_left₀ (by push_cast; linarith)
        push_cast; linarith

end Helpers

theorem convex_measure_le_of_log_inj_lem_6 : ∃ C c : ℕ, ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) (sc : CoreArithmeticNs3364) (g : CoreArithmeticNs2422), ConvexMeasureNs1330 c sc g →
    ∀ (ε Θ : ℝ) (r κ m N : ℕ) [NeZero N] (ϖ : ℝ≥0) (i₀ kl val_fld_1420 : ℕ),
      ConvexMeasureNs2232 C c sc g ε Θ r κ m N ϖ i₀ kl val_fld_1420 →
    ∀ 𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ), Function.Injective (convexMeasureDef_790 𝓔 N) →
    ∀ IsMatrixLinearNePred4 : ℝ, (∀ x α, |(convexMeasureDef_790 𝓔 N x α : ℝ)| ≤ IsMatrixLinearNePred4) → Real.log IsMatrixLinearNePred4 ≤ Θ ^ 2 →
    ∀ R : ℕ, (ϖ : ℝ) * Θ ^ C ≤ R → (R : ℝ) ≤ ϖ * sc.T →
      0 ≤ PolynomialRingsNs52.coreArithmeticDef_414 (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R) ∧ PolynomialRingsNs52.coreArithmeticDef_414 (matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R) * ConvexMeasureNs1482.tendstoDef sc 6 ≤ 1 := by
  refine ⟨0, 2916, ?_⟩
  intro w sc g hE ε Θ r κ m N _ ϖ i₀ kl val_fld_1420 hS 𝓔 hinj IsMatrixLinearNePred4 h_abs_hyp_42 diff_on_diff_exists_lem_8 R hR1 h_le_hyp_668
  by_cases hX : ∃ X : towerBound → MatrixLinearNs2330 𝓔 N, MatrixLinearNs1134 X
  · obtain ⟨X, h_det_hyp_82⟩ := hX
    rw [PolynomialRingsNs52.matrix_linear_exists_lem_1344 _ X h_det_hyp_82]
    refine ⟨convex_measure_eq_zero_lem_728 _, ?_⟩
    have hT := sc.artin_galois_le_lem_1846
    have hΘ := hS.core_arithmetic_le_lem_686
    have hβ : (100 : ℝ) ≤ g.β := by
      have hw := hE.exp_eventually_lem_18.2.2.2.1
      have : sc.T ≤ sc.T ^ 2916 := le_self_pow₀ (by linarith) (by norm_num)
      linarith
    have h_le_hyp_862 : (40 : ℝ) ≤ ϖ := by
      rw [hS.val_fld_4342]
      have : 1 ≤ Real.exp (i₀ * g.η) := Real.one_le_exp (by have := g.val_fld_6058; positivity)
      nlinarith
    have h_lt_hyp_78 : 0 < ϖ := by exact_mod_cast (show (0 : ℝ) < ϖ by linarith)
    have h_le_hyp_2576 : 1 ≤ κ := by
      rw [hS.prop_fld_498]
      exact Nat.one_le_iff_ne_zero.mpr (by
        have := hS.ε_pos
        exact (Nat.ceil_pos.mpr (by positivity)).ne')
    have h_step_hyp_14068 : 0 ≤ IsMatrixLinearNePred4 :=
      le_trans (abs_nonneg _) (h_abs_hyp_42 (X (Classical.arbitrary towerBound)) (⟨0, h_le_hyp_2576⟩, 0))
    have hm : (m : ℝ) ≤ Θ := le_trans (by exact_mod_cast hS.prop_fld_800) hS.r_le
    have hκ : (κ : ℝ) ≤ Θ := hS.val_fld_5624
    have h_log_eq_hyp_6 : Real.log (2 * IsMatrixLinearNePred4 + 1) ≤ 2 * Θ ^ 2 := by
      rcases le_or_gt IsMatrixLinearNePred4 1 with h1 | h1
      · have : Real.log (2 * IsMatrixLinearNePred4 + 1) ≤ Real.log 3 := Real.log_le_log (by linarith) (by linarith)
        have h3 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
          linarith
        nlinarith
      · have h3 : Real.log (2 * IsMatrixLinearNePred4 + 1) ≤ Real.log 3 + Real.log IsMatrixLinearNePred4 := by
          rw [← Real.log_mul (by norm_num) (by linarith)]
          exact Real.log_le_log (by linarith) (by linarith)
        have h4 : Real.log 3 ≤ 2 := by
          have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num)
          linarith
        nlinarith
    have h_le_hyp_12128 : (0 : ℝ) < Fintype.card (MatrixLinearNs2330 𝓔 N) := by
      have : Nonempty (MatrixLinearNs2330 𝓔 N) := ⟨X (Classical.arbitrary towerBound)⟩
      exact_mod_cast Fintype.card_pos
    have hL : Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N)) ≤ 4 * Θ ^ 4 := by
      have hc := card_le_of_inj_abs_lem 𝓔 hinj h_abs_hyp_42 h_step_hyp_14068
      have h1 : Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * IsMatrixLinearNePred4 + 1) := by
        rw [← Real.log_pow]
        exact Real.log_le_log h_le_hyp_12128 hc
      have h2 : ((κ * (m + 1) : ℕ) : ℝ) ≤ 2 * Θ ^ 2 := by
        push_cast
        nlinarith
      have h3 : 0 ≤ Real.log (2 * IsMatrixLinearNePred4 + 1) := Real.log_nonneg (by linarith)
      calc Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N)) ≤ (κ * (m + 1) : ℕ) * Real.log (2 * IsMatrixLinearNePred4 + 1) := h1
        _ ≤ (2 * Θ ^ 2) * (2 * Θ ^ 2) := mul_le_mul h2 h_log_eq_hyp_6 h3 (by positivity)
        _ = 4 * Θ ^ 4 := by ring
    have hsq : √(Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N))) ≤ 2 * Θ ^ 2 := by
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
    have hF : ∀ v (Y : towerBound → MatrixLinearNs2330 𝓔 N), MatrixLinearNs1134 Y → norm_integral_eq_of_measurable_lem ((convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N)).Y Y) ≤ 2 * Θ ^ 3 := by
      intro v Y hY
      refine (convex_measure_prop_lem_1314 v (convexMeasureDef_790 𝓔 N) Y hY).trans ?_
      calc (m : ℝ) * √(Real.log (Fintype.card (MatrixLinearNs2330 𝓔 N))) ≤ Θ * (2 * Θ ^ 2) :=
            mul_le_mul hm hsq (Real.sqrt_nonneg _) (by linarith)
        _ = 2 * Θ ^ 3 := by ring
    have hH := convex_measure_le_lem_3208 h_lt_hyp_78 R (fun v => convexMeasureDef_10 (w := w) m v (convexMeasureDef_790 𝓔 N)) hF X h_det_hyp_82
    have h_eq_hyp_4572 : norm_integral_eq_of_measurable_lem ((matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R).Y X) ≤ norm_integral_eq_of_measurable_lem ((MatrixLinearNs2814 (w := w) 𝓔 N ϖ R).Y X) :=
      convex_measure_le_lem_4114 _ h_det_hyp_82.1 ((MatrixLinearNs2814 (w := w) 𝓔 N ϖ R).fix X h_det_hyp_82)
    have hb : norm_integral_eq_of_measurable_lem ((matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R).Y X) ≤ Θ ^ 4 := by
      have h_le_hyp_12202 : (2 : ℝ) / ϖ + 22 / ϖ ≤ 1 := by
        rw [show (2 : ℝ) / ϖ + 22 / ϖ = 24 / ϖ by ring, div_le_one (by linarith)]
        linarith
      have : norm_integral_eq_of_measurable_lem ((MatrixLinearNs2814 (w := w) 𝓔 N ϖ R).Y X) ≤ 3 * ((4 * (2 * Θ ^ 3) + 2 / ϖ) + 22 / ϖ) := hH
      have h_le_hyp_2042 : 1 ≤ Θ ^ 3 := one_le_pow₀ (by linarith)
      have h4 : Θ ^ 4 = Θ * Θ ^ 3 := by ring
      have h5 : 100 * Θ ^ 3 ≤ Θ * Θ ^ 3 := mul_le_mul_of_nonneg_right hΘ (by linarith)
      linarith
    have deriv_coeff_nat_deg_le_lem_6 := hS.prop_fld_538
    have val_fld_2864 : 0 < sc.T := by linarith
    have h_le_hyp_6660 : 0 ≤ Θ := by linarith
    have h_eq_hyp_322 : Θ ^ 4 ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) := by
      have h1 : (Θ ^ 2916 : ℝ) ^ ((1 / 3 : ℝ) ^ 6) ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) :=
        Real.rpow_le_rpow (by positivity) deriv_coeff_nat_deg_le_lem_6 (by positivity)
      have h2 : (Θ ^ 2916 : ℝ) ^ ((1 / 3 : ℝ) ^ 6) = Θ ^ 4 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul h_le_hyp_6660,
          show ((2916 : ℕ) : ℝ) * (1 / 3 : ℝ) ^ 6 = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [h2] at h1
      exact h1
    have h_sum_hyp_8 : ConvexMeasureNs1482.tendstoDef sc 6 = (sc.T ^ ((1 / 3 : ℝ) ^ 6))⁻¹ := by
      unfold ConvexMeasureNs1482.tendstoDef
      rw [Real.rpow_neg val_fld_2864.le]
    have h_step_hyp_51018 : 0 ≤ ConvexMeasureNs1482.tendstoDef sc 6 := by
      unfold ConvexMeasureNs1482.tendstoDef
      positivity
    calc norm_integral_eq_of_measurable_lem ((matrix_linear_le_lem_562 (w := w) 𝓔 N ϖ R).Y X) * ConvexMeasureNs1482.tendstoDef sc 6 ≤ Θ ^ 4 * ConvexMeasureNs1482.tendstoDef sc 6 :=
          mul_le_mul_of_nonneg_right hb h_step_hyp_51018
      _ ≤ sc.T ^ ((1 / 3 : ℝ) ^ 6) * ConvexMeasureNs1482.tendstoDef sc 6 := mul_le_mul_of_nonneg_right h_eq_hyp_322 h_step_hyp_51018
      _ = 1 := by rw [h_sum_hyp_8, mul_inv_cancel₀ (by positivity)]
  · simp [PolynomialRingsNs52.coreArithmeticDef_414, hX]

end ArtinDedekindLSeries.Filter
