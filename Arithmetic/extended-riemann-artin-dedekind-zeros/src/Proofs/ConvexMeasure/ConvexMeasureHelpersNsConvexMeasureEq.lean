module

public import Proofs.ConvexMeasure.ConvexMeasureNs1862ExpEq
public import Proofs.ConvexMeasure.ConvexMeasureNs1132ConvexMeasureEq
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

namespace ArtinDedekindLSeries.ConvexMeasureHelpersNs

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter ArtinDedekindLSeries.Filter.ConvexMeasureNs1862


variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem convex_measure_eq_zero_lem_376 (p : w.A.M.F) : norm_integral_eq_of_measurable_lem p = dist p 0 := by
  rw [← convex_measure_le_lem_3588 (0 : w.A.M.F) p, convex_measure_eq_lem_2438, dist_comm]

theorem convex_measure_eq_zero_lem_444 : H (IsPrimeLePred116 (∅ : Finset CombinatoricsGraphNs16)) = 0 := by
  unfold H
  have hs : ∀ c : ((n : ↥(∅ : Finset CombinatoricsGraphNs16)) → Fin (ConvexMeasureTypeclass.size (n : CombinatoricsGraphNs16))),
      (card_abs_prod_le_lem fun ω => IsPrimeLePred116 (∅ : Finset CombinatoricsGraphNs16) ω = c) = 1 := by
    intro c
    have : (fun ω => IsPrimeLePred116 (∅ : Finset CombinatoricsGraphNs16) ω = c) = fun _ => True :=
      funext fun ω => propext ⟨fun _ => trivial, fun _ => Subsingleton.elim _ _⟩
    rw [this]
    simp [card_abs_prod_le_lem]
  simp [hs]

theorem convex_measure_eq_zero_lem_350 {Γ : Type} (Z : towerBound → Γ) : ConvexMeasureConeNs2 Z (0 : w.A.M.F) := PlacedTensorLiouville.MatrixLinearNs370.Chain2.zmod_eventually_lem_12 Z

theorem convex_measure_eq_zero_lem_484 (θ : ℝ≥0) : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ (0 : w.A.M.F)) = 0 := by
  have hB : (WittSubspaceNs122.core_arithmetic_le_lem_6 (∅ : Finset CombinatoricsGraphNs16)).Is (IsPrimeLePred116 (∅ : Finset CombinatoricsGraphNs16)) := by
    rw [CombinatoricsGraphNs104.convex_measure_iff_lem_158]
    ext a b
    unfold PlacedTensorLiouville.coreArithmeticDef_826
    exact Iff.rfl
  rw [abs_le_lem_1736 hB (convex_measure_eq_zero_lem_350 _) θ]
  have hneg : norm_integral_eq_of_measurable_lem (convexMeasureDef_424 w.A.toConvexMeasureNs210 (∅ : Finset CombinatoricsGraphNs16)) = 0 := by
    have h2 := (convex_measure_eq_lem_1878 (W := w.A.toConvexMeasureNs210) (∅ : Finset CombinatoricsGraphNs16)).2
    rw [convex_measure_eq_zero_lem_444] at h2
    exact pow_eq_zero_iff (n := 2) (by norm_num) |>.mp h2
  have hB' : WittSubspaceNs122.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 (WittSubspaceNs122.core_arithmetic_le_lem_6 (∅ : Finset CombinatoricsGraphNs16)) = convexMeasureDef_424 w.A.toConvexMeasureNs210 ∅ := by
    simp [WittSubspaceNs122.mvpoly_poly_eq_lem_14, WittSubspaceNs122.core_arithmetic_le_lem_6]
  refine le_antisymm ?_ (convex_measure_eq_zero_lem_728 _)
  calc norm_integral_eq_of_measurable_lem (absDef_484 (IsPrimeLePred116 ∅) (0 ⊞₂ θ • WittSubspaceNs122.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 (WittSubspaceNs122.core_arithmetic_le_lem_6 ∅)))
      ≤ norm_integral_eq_of_measurable_lem (0 ⊞₂ θ • WittSubspaceNs122.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 (WittSubspaceNs122.core_arithmetic_le_lem_6 (∅ : Finset CombinatoricsGraphNs16))) := Lift.convex_measure_le_lem_3418 _ _
    _ ≤ norm_integral_eq_of_measurable_lem (0 : w.A.M.F) + norm_integral_eq_of_measurable_lem (θ • WittSubspaceNs122.mvpoly_poly_eq_lem_14 w.A.toConvexMeasureNs210 (WittSubspaceNs122.core_arithmetic_le_lem_6 (∅ : Finset CombinatoricsGraphNs16))) :=
        PlacedTensorLiouville.MatrixLinearNs370.Chain2.convex_measure_le_lem_1508 _ _
    _ = 0 := by rw [convex_measure_iff_lem_362, convex_measure_eq_lem_6884, hB', hneg]; simp

theorem convex_measure_le_lem_4090 (θ : ℝ≥0) {Γ : Type} {Z : towerBound → Γ} (IsConvexMeasureExistsPred82 : Loc Z) {u : w.A.M.F} (hu : ConvexMeasureConeNs2 Z u) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ u) ≤ norm_integral_eq_of_measurable_lem u := by
  have h1 := convex_measure_le_lem_2350 (W := w.A.toConvexMeasureNs210) (hu.convex_measure_eq_lem_7594 IsConvexMeasureExistsPred82) ((convex_measure_eq_zero_lem_350 (w := w) Z).convex_measure_eq_lem_7594 IsConvexMeasureExistsPred82) θ
  have h2 := dist_triangle (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ u) (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ 0) 0
  rw [convex_measure_eq_zero_lem_376, convex_measure_eq_zero_lem_376]
  rw [← convex_measure_eq_zero_lem_376 (core_arithmetic_prop_lem_2 w.A.toConvexMeasureNs210 θ 0), convex_measure_eq_zero_lem_484] at h2
  rw [← convex_measure_eq_zero_lem_376 u] at h1 ⊢
  linarith

theorem convex_measure_le_lem_2148 (R : ℝ) (hR : 0 ≤ R) : ConvexMeasureExactNs (0 : w.A.M.F) R := by
  refine ⟨?_, ?_⟩
  · simp [FilteredRingGrading.convex_measure_ne_zero_lem_168, show -R ≤ 0 by linarith]
  · intro a ha
    simp [FilteredRingGrading.convex_measure_ne_zero_lem_168, show ¬ a ≤ 0 by intro h; linarith]

theorem convex_measure_eq_zero_lem_598 : PolynomialRingsNs52.IsInjNeZeroPred (![0, 1, 2] : Fin 3 → ℤ) (1, 0) :=
  ⟨by decide, fun v => by simp⟩

theorem abs_sum_eq_zero_lem_12 {σ : Type} (s : Finset σ) : core_arithmetic_prop_lem_1546 s (fun _ => (0 : w.A.M.F)) = 0 := by
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, List.foldr_cons, ih, convex_measure_eq_lem_2438]

theorem sum_le_lem_558 {σ : Type} (s : Finset σ) (u : σ → w.A.M.F) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 s u) ≤ ∑ i ∈ s, norm_integral_eq_of_measurable_lem (u i) := by
  have h := sum_le_lem_206 s u (fun _ => (0 : w.A.M.F))
  rw [abs_sum_eq_zero_lem_12] at h
  rw [convex_measure_eq_zero_lem_376]
  simpa [← convex_measure_eq_zero_lem_376] using h
theorem convex_measure_le_lem_618 {Γ : Type} [Fintype Γ] {ϖ : ℝ≥0} (hϖ : 0 < ϖ) (R : ℕ) (z : Node2 → ConvexMeasureNs1988 w Γ)
    {F : ℝ} (hz : ∀ v (X : towerBound → Γ), MatrixLinearNs1134 X → norm_integral_eq_of_measurable_lem ((z v).Y X) ≤ F) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem ((convexMeasureDef_876 ϖ R z).Y X) ≤ 3 * ((4 * F + 2 / ϖ) + 22 / ϖ) := by
  have h1 : PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R fun i => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (z (injAbsDef_2 i)))
      (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R fun _ => PolynomialRingsNs52.mvpoly_poly_eq_lem_20) (4 * F + 2 / ϖ) := by
    refine PolynomialRingsNs52.MatrixLinearExpansionNs.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 convex_measure_eq_zero_lem_598 (by norm_num) hϖ R (fun i Y hY => ?_)
    show dist (mvpolyPolyDef_574 (injAbsDef_2 i) • (z (injAbsDef_2 i)).Y Y) 0 ≤ 4 * F
    rw [← convex_measure_eq_zero_lem_376, convex_measure_eq_lem_6884]
    have hc : (mvpolyPolyDef_574 (injAbsDef_2 i) : ℝ) ≤ 4 := by
      fin_cases i <;> simp [mvpolyPolyDef_574, injAbsDef_2] <;> norm_num
    have hF := hz (injAbsDef_2 i) Y hY
    have h0 := convex_measure_eq_zero_lem_728 ((z (injAbsDef_2 i)).Y Y)
    nlinarith [NNReal.coe_nonneg (mvpolyPolyDef_574 (injAbsDef_2 i))]
  have h2 : PolynomialRingsNs52.MatrixLinearExpansionNs (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R fun _ => (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Γ)) PolynomialRingsNs52.mvpoly_poly_eq_lem_20
      (2 * 0 + 22 / ϖ) := by
    refine PolynomialRingsNs52.convex_measure_eq_of_inj_lem_52 inj_eq_lem_582 convex_measure_eq_zero_lem_598 (by norm_num) hϖ PolynomialRingsNs52.mvpoly_poly_eq_lem_20 (fun Y hY => ?_)
    exact ⟨0, convex_measure_le_lem_2148 _ (by positivity), by simp [PolynomialRingsNs52.mvpoly_poly_eq_lem_20]⟩
  have e1 := h1 X hX
  have e2 := h2 X hX
  show norm_integral_eq_of_measurable_lem ((3 : ℝ≥0) • (PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R _).Y X) ≤ _
  rw [convex_measure_eq_lem_6884, convex_measure_eq_zero_lem_376]
  have matrix_linear_eq_lem_9940 := dist_triangle ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R fun i => ConvexMeasureNs1988.smul (mvpolyPolyDef_574 (injAbsDef_2 i)) (z (injAbsDef_2 i))).Y X)
    ((PolynomialRingsNs52.polynomial_rings_mem_of_has_deriv_deriv_lem inj_eq_lem_582 (1, 0) ϖ R fun _ => (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Γ)).Y X) 0
  have : (PolynomialRingsNs52.mvpoly_poly_eq_lem_20 : ConvexMeasureNs1988 w Γ).Y X = 0 := rfl
  rw [this] at e2
  push_cast
  linarith

theorem convex_measure_eq_lem_5042 {Γ Δ : Type} {X : towerBound → Γ} (hX : Loc X) (f : Γ → Δ) : Loc (fun o => f (X o)) := by
  obtain ⟨I, hI⟩ := hX
  exact ⟨I, fun a b h => congrArg f (hI h)⟩

theorem convex_measure_prop_lem_1738 {Γ Φ : Type} [Fintype Γ] {m : ℕ} (v : Node2) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) :
    norm_integral_eq_of_measurable_lem ((convexMeasureDef_10 (w := w) m v T).Y X) ≤ m * √(Real.log (Fintype.card Γ)) := by
  show norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 (Finset.range m) fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (T (X o))) ≤ _
  refine (sum_le_lem_558 _ _).trans ?_
  have hi : ∀ i, norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (T (X o))) ≤ √(Real.log (Fintype.card Γ)) := by
    intro i
    have hl := convex_measure_eq_lem_5042 hX.1 (fun x => IsConvexMeasureLePred98 v i (T x))
    rw [← Real.sqrt_sq (convex_measure_eq_zero_lem_728 _), convex_measure_eq_lem_5852 hl]
    apply Real.sqrt_le_sqrt
    rw [← MatrixLinearNs1134.H hX]
    exact log_card_sum_le_lem_82 hX.1 (fun a b h => by simp [h])
  calc ∑ i ∈ Finset.range m, norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsConvexMeasureLePred98 v i (T (X o)))
      ≤ ∑ _i ∈ Finset.range m, √(Real.log (Fintype.card Γ)) := Finset.sum_le_sum fun i _ => hi i
    _ = m * √(Real.log (Fintype.card Γ)) := by simp

theorem card_le_of_inj_abs_lem_2 {κ m N : ℕ} [NeZero N] (𝓔 : Finset (MatrixLinearNs1586 κ m → ℤ)) (hinj : Function.Injective (convexMeasureDef_790 𝓔 N))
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


theorem convex_measure_le_lem_3548 (g : CoreArithmeticNs2422) (i₀ kl val_fld_1420 m j : ℕ) (μ : ℝ) :
    Cone.IsPrimeZmodLtPred4 m ((IsExpEqPred g i₀ kl val_fld_1420).indicator 1) j μ ≤ 1 := by
  unfold Cone.IsPrimeZmodLtPred4
  split_ifs
  · by_cases h : μ ∈ IsExpEqPred g i₀ kl val_fld_1420
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  · simp

theorem measurable_eq_lem_100 (g : CoreArithmeticNs2422) (i₀ kl val_fld_1420 : ℕ) : MeasurableSet (IsExpEqPred g i₀ kl val_fld_1420) :=
  Finset.measurableSet_biUnion _ fun i _ => by unfold CoreArithmeticNs2422.absDef_114; exact measurableSet_Ioc

theorem measurable_prop_lem_82 (g : CoreArithmeticNs2422) (i₀ kl val_fld_1420 m j : ℕ) :
    Measurable (Cone.IsPrimeZmodLtPred4 m ((IsExpEqPred g i₀ kl val_fld_1420).indicator 1) j) := by
  unfold Cone.IsPrimeZmodLtPred4
  split_ifs
  · exact measurable_const.indicator (measurable_eq_lem_100 g i₀ kl val_fld_1420)
  · exact measurable_const

theorem convex_measure_mem_lem_390 {g : CoreArithmeticNs2422} {i₀ kl val_fld_1420 i : ℕ} (hi : i ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420)) {μ : ℝ}
    (hμ : μ ∈ g.absDef_114 i) : μ ∈ IsExpEqPred g i₀ kl val_fld_1420 :=
  Set.mem_iUnion₂.2 ⟨i, hi, hμ⟩

theorem convex_measure_prop_lem_788 {g : CoreArithmeticNs2422} {i₀ kl val_fld_1420 : ℕ} (artin_galois_exists_lem_838 : kl ≤ i₀) (m : ℕ) :
    (ConvexMeasureNs1132.convexMeasureDef_244 g i₀ kl val_fld_1420).CoreArithmeticNs2604 (Cone.IsPrimeZmodLtPred4 m ((IsExpEqPred g i₀ kl val_fld_1420).indicator 1)) := by
  refine ⟨fun j i hi μ hμ μ' hμ' => ?_, fun j μ hμ => ?_⟩
  · have hi' : i < kl + val_fld_1420 := hi
    rw [ConvexMeasureNs1132.convex_measure_eq_lem_2086] at hμ hμ'
    have hmem : i + (i₀ - kl) ∈ Finset.Ico (i₀ - kl) (i₀ + val_fld_1420) := Finset.mem_Ico.2 ⟨by omega, by omega⟩
    have h1 := convex_measure_mem_lem_390 hmem hμ
    have h2 := convex_measure_mem_lem_390 hmem hμ'
    unfold Cone.IsPrimeZmodLtPred4
    split_ifs
    · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h2]
      rfl
    · rfl
  · have hn : μ ∉ IsExpEqPred g i₀ kl val_fld_1420 := by
      intro h
      obtain ⟨i', hi', hμ'⟩ := Set.mem_iUnion₂.1 h
      have hi'' := Finset.mem_Ico.1 hi'
      have h3 := hμ (i' - (i₀ - kl)) (by show i' - (i₀ - kl) < kl + val_fld_1420; omega)
      rw [ConvexMeasureNs1132.convex_measure_eq_lem_2086, Nat.sub_add_cancel hi''.1] at h3
      exact h3 hμ'
    unfold Cone.IsPrimeZmodLtPred4
    split_ifs
    · exact Set.indicator_of_notMem hn _
    · rfl

theorem convex_measure_le_of_log_lem_8 {g : CoreArithmeticNs2422} {m n i₀ kl val_fld_1420 : ℕ} {ε : ℝ} (hmn : m ≤ n) (artin_galois_exists_lem_838 : kl ≤ i₀)
    (hε : 0 < ε) (prop_fld_734 : ε ≤ 1 / 10) (h_ne_hyp_194 : val_fld_1420 = ⌈Real.log 2 / g.η⌉₊) (h_le_hyp_2592 : kl = ⌈Real.log ε⁻¹ / g.η⌉₊) :
    sumIntegralDef n (Cone.IsPrimeZmodLtPred4 m ((IsExpEqPred g i₀ kl val_fld_1420).indicator 1))
      (Cone.IsPrimeZmodLtPred4 m ((IsExpEqPred g i₀ kl val_fld_1420).indicator 1)) ≤ m * ε⁻¹ := by
  have matrix_linear_mem_lem_1702 : sumIntegralDef n (Cone.IsPrimeZmodLtPred4 m ((IsExpEqPred g i₀ kl val_fld_1420).indicator 1))
      (Cone.IsPrimeZmodLtPred4 m ((IsExpEqPred g i₀ kl val_fld_1420).indicator 1)) =
      sumIntegralDef m (Cone.IsPrimeZmodLtPred4 m ((IsExpEqPred g i₀ kl val_fld_1420).indicator 1))
        (Cone.IsPrimeZmodLtPred4 m ((IsExpEqPred g i₀ kl val_fld_1420).indicator 1)) := by
    unfold sumIntegralDef
    symm
    refine Finset.sum_subset (Finset.range_mono hmn) fun j _ hj => ?_
    have hj' : ¬ j < m := by simpa using hj
    simp [Cone.IsPrimeZmodLtPred4, hj']
  rw [matrix_linear_mem_lem_1702]
  refine (convex_measure_le_of_measurable_lem_44 (convex_measure_prop_lem_788 artin_galois_exists_lem_838 m) (convex_measure_le_lem_3548 g i₀ kl val_fld_1420 m)
    (measurable_prop_lem_82 g i₀ kl val_fld_1420 m)).trans ?_
  have hη := g.val_fld_6058
  have h_ne_zero_hyp_608 : 0 ≤ Real.log ε⁻¹ := Real.log_nonneg (by
    rw [le_inv_comm₀ (by norm_num) hε]; linarith)
  have h_step_hyp_32868 : (10 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε]
    linarith
  have val_fld_1682 : Real.log ε⁻¹ ≤ ε⁻¹ - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have polynomial_rings_mem_of_mvpoly_poly_lem_170 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  have h_log_le_hyp_884 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc1 : (kl : ℝ) < Real.log ε⁻¹ / g.η + 1 := by
    rw [h_le_hyp_2592]
    exact Nat.ceil_lt_add_one (div_nonneg h_ne_zero_hyp_608 hη.le)
  have norm_le_lem_26 : (val_fld_1420 : ℝ) < Real.log 2 / g.η + 1 := by
    rw [h_ne_hyp_194]
    exact Nat.ceil_lt_add_one (div_nonneg h_log_le_hyp_884 hη.le)
  have h_le_hyp_6070 := g.prop_fld_1322
  have hK : ((ConvexMeasureNs1132.convexMeasureDef_244 g i₀ kl val_fld_1420).K : ℝ) * (ConvexMeasureNs1132.convexMeasureDef_244 g i₀ kl val_fld_1420).η ≤ ε⁻¹ := by
    show ((kl + val_fld_1420 : ℕ) : ℝ) * g.η ≤ ε⁻¹
    push_cast
    have e1 : Real.log ε⁻¹ / g.η * g.η = Real.log ε⁻¹ := div_mul_cancel₀ _ hη.ne'
    have e2 : Real.log 2 / g.η * g.η = Real.log 2 := div_mul_cancel₀ _ hη.ne'
    nlinarith
  exact mul_le_mul_of_nonneg_left hK (Nat.cast_nonneg m)

end ArtinDedekindLSeries.ConvexMeasureHelpersNs
