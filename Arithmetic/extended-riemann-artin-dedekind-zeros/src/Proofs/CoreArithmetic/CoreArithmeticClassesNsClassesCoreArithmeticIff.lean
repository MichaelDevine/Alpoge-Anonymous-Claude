module

public import Proofs.ConvexMeasure.FilterAbsLe
public import Proofs.ConvexMeasure.ArtinDedekindLSeriesOneConvexMeasureStruct30
public import Proofs.ConvexMeasure.ConvexMeasureNs1828ConvexMeasureMem
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs230LogCardLe

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.Base.CoreArithmeticClassesNs

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 ArtinDedekindLSeries.PolynomialRingsNs52 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.Filter

section Classes

variable {Γ β : Type} [Fintype Γ]

def IsCoreArithmeticIffPred74 (f : Γ → β) (x : Γ) : Finset Γ :=
  @Finset.filter Γ (fun y => f y = f x) (fun _ => Classical.propDecidable _) Finset.univ

theorem core_arithmetic_iff_lem_244 (f : Γ → β) (a b : Γ) : IsCoreArithmeticIffPred74 f a = IsCoreArithmeticIffPred74 f b ↔ f a = f b := by
  constructor
  · intro h
    have ha : a ∈ IsCoreArithmeticIffPred74 f a := by simp [IsCoreArithmeticIffPred74]
    rw [h] at ha
    simpa [IsCoreArithmeticIffPred74] using ha
  · intro h
    ext y
    simp [IsCoreArithmeticIffPred74, h]

end Classes

variable {w : AnalyticZeroFree.CombinatoricsGraphNs232}

theorem core_arithmetic_eq_lem_18022 {Γ β : Type} [Fintype Γ] (f : Γ → β) (X : towerBound → Γ) :
    IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => IsCoreArithmeticIffPred74 f (X o)) = IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => f (X o)) := by
  have hk : Setoid.ker (fun o => IsCoreArithmeticIffPred74 f (X o)) = Setoid.ker (fun o => f (X o)) :=
    Setoid.ext fun a b => core_arithmetic_iff_lem_244 f (X a) (X b)
  unfold IsMvpolyPolyIdealEqZeroPred12
  rw [hk]

theorem sum_le_lem_1500 {Y : Type} [MetricSpace Y] [CoreArithmeticNs3666 Y] [CoreArithmeticNs176 Y] {κ : Type} (s : Finset κ)
    (u : κ → Y) : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 s u) ≤ ∑ i ∈ s, norm_integral_eq_of_measurable_lem (u i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  generalize s.toList = l
  induction l with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (AnalyticZeroFree.CombinatoricsGraphNs230.combinatorics_graph_le_lem_520 _ _).trans (add_le_add le_rfl ih)

theorem core_arithmetic_le_lem_2918 {Θ : Type} {Z : towerBound → Θ} (IsConvexMeasureExistsPred82 : Loc Z) {σ : ℝ} (hσ : 0 ≤ σ) (hH : H Z ≤ σ ^ 2) :
    norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) ≤ σ := by
  have h2 := convex_measure_eq_lem_5852 (W := w.A.toConvexMeasureNs210) IsConvexMeasureExistsPred82
  have h0 : 0 ≤ norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 Z) := by
    show 0 ≤ dist _ _
    exact dist_nonneg
  nlinarith

section MatrixLinearTransportNs

variable {Γ Φ : Type} [Fintype Γ] {m : ℕ}

def IsCoreArithmeticLePred162 (v : Node2) (T : Γ → Φ × Fin (m + 1) → ℤ) (i : ℕ) : Γ → Finset Γ :=
  IsCoreArithmeticIffPred74 fun x => IsConvexMeasureLePred98 v i (T x)

theorem core_arithmetic_eq_lem_25406 (v : Node2) {i j : ℕ} (hij : i ≤ j) {x y : Φ × Fin (m + 1) → ℤ}
    (h : IsConvexMeasureLePred98 v j x = IsConvexMeasureLePred98 v j y) : IsConvexMeasureLePred98 v i x = IsConvexMeasureLePred98 v i y := by
  funext p
  exact congrFun h (p.1, ⟨p.2.1, le_trans p.2.2 hij⟩)

theorem core_arithmetic_eq_lem_5964 (v : Node2) (T : Γ → Φ × Fin (m + 1) → ℤ) (i : ℕ) {X : towerBound → Γ} (hX : Loc X) :
    Loc fun o => IsCoreArithmeticLePred162 v T i (X o) := by
  obtain ⟨I, hI⟩ := hX
  refine ⟨I, fun x y hxy => ?_⟩
  show IsCoreArithmeticLePred162 v T i (X x) = IsCoreArithmeticLePred162 v T i (X y)
  rw [hI hxy]

theorem core_arithmetic_le_of_log_card_lem_2 (v : Node2) (T : Γ → Φ × Fin (m + 1) → ℤ) (i : ℕ) {σ : ℝ}
    (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) :
    H (fun o => IsCoreArithmeticLePred162 v T i (X o)) ≤ σ ^ 2 := by
  have h1 : H (fun o => IsCoreArithmeticLePred162 v T i (X o)) ≤ H X :=
    log_card_sum_le_lem_82 hX.1 fun ω ω' h => by simp only [h]
  rw [MatrixLinearNs1134.H hX] at h1
  exact h1.trans hH

def absDef_8 (v : Node2) (T : Γ → Φ × Fin (m + 1) → ℤ) : ℕ → ConvexMeasureNs1988 w Γ
  | 0 => PolynomialRingsNs52.mvpoly_poly_eq_lem_20
  | k + 1 => convex_measure_prop_lem_130 1 (IsCoreArithmeticLePred162 v T k) (absDef_8 v T k)

theorem core_arithmetic_prop_lem_3470 (v : Node2) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : towerBound → Γ) (hX : MatrixLinearNs1134 X) (k : ℕ) :
    (absDef_8 (w := w) v T k).Y X =
      core_arithmetic_prop_lem_1546 (Finset.range k) fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsCoreArithmeticLePred162 v T i (X o) := by
  obtain ⟨𝒦, h_step_hyp_13302, hmem⟩ := ArtinDedekindLSeries.CoreArithmeticNs32.ConvexMeasureNs1828.convex_measure_mem_lem_30 (w := w) X hX (IsCoreArithmeticLePred162 v T) (by
    intro i j hij a b hab
    simp only [IsCoreArithmeticLePred162, core_arithmetic_iff_lem_244] at hab ⊢
    exact core_arithmetic_eq_lem_25406 v hij hab)
  induction k with
  | zero =>
    show (0 : w.A.M.F) = _
    rw [Finset.range_zero, CombinatoricsGraphVarNs.convex_measure_eq_zero_lem_830]
  | succ k ih =>
    rw [CombinatoricsGraphVarNs.combinatorics_graph_eq_lem_2848 h_step_hyp_13302 (fun i _ => hmem i), ← ih]
    show (absDef_8 (w := w) v T k).Y X ⊞₂ (1 : ℝ≥0) • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun o => IsCoreArithmeticLePred162 v T k (X o)) = _
    rw [one_smul]

theorem core_arithmetic_prop_lem_1770 (v : Node2) (T : Γ → Φ × Fin (m + 1) → ℤ) (X : towerBound → Γ) :
    (convexMeasureDef_10 (w := w) m v T).Y X =
      core_arithmetic_prop_lem_1546 (Finset.range m) fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsCoreArithmeticLePred162 v T i (X o) := by
  show convexMeasureDef_194 (w := w) v T X = _
  unfold convexMeasureDef_194
  congr 1
  funext i
  exact (core_arithmetic_eq_lem_18022 (w := w) (fun x => IsConvexMeasureLePred98 v i (T x)) X).symm

theorem core_arithmetic_prop_of_log_card_lem_12 {S S₁ δ σ : ℝ} (hr : ConvexMeasureStruct30 S S₁ δ) (v : Node2) (T : Γ → Φ × Fin (m + 1) → ℤ)
    (hσ : 1 ≤ σ) (h_step_hyp_15786 : σ ≤ S₁) (hH : Real.log (Fintype.card Γ) ≤ σ ^ 2) {a b : ℝ}
    (ha : a = 20 * σ * (1 + Real.log (σ / δ)) + 1) (hb : b = S₁ ^ 6 * Real.log S) (ha0 : 0 ≤ a)
    (polynomial_rings_eq_lem_496 : 0 ≤ b) (k : ℕ) (hk : k * a ≤ S₁) (abs_eq_lem_1206 : k * b ≤ S / 10 ^ 9) :
    WittSubspaceNs42 (absDef_8 (w := w) v T k) (k * a) (k * b) (k * (3 * δ)) := by
  induction k with
  | zero =>
    simp only [Nat.cast_zero, zero_mul]
    intro X _
    exact ⟨0, IsRat.mvpoly_poly_eq_lem_20 w.witt_subspace_eq_of_mvpoly_poly_lem_350, by simp [absDef_8, PolynomialRingsNs52.mvpoly_poly_eq_lem_20]⟩
  | succ k ih =>
    have hk' : (k : ℝ) * a ≤ S₁ := le_trans (by push_cast at hk ⊢; nlinarith) hk
    have h_step_hyp_8338 : (k : ℝ) * b ≤ S / 10 ^ 9 := le_trans (by push_cast at abs_eq_lem_1206 ⊢; nlinarith) abs_eq_lem_1206
    have h1 : ((1 : ℝ≥0) : ℝ) ≤ S₁ := by
      have := hr.prop_fld_2148
      simp only [NNReal.coe_one]
      linarith
    have step := log_prop_lem_42 hr 1 h1 (IsCoreArithmeticLePred162 v T k) hσ h_step_hyp_15786 (core_arithmetic_le_of_log_card_lem_2 v T k hH) hk' h_step_hyp_8338 (ih hk' h_step_hyp_8338)
    refine witt_subspace_prop_lem_1006 step (le_of_eq ?_) (le_of_eq ?_) (le_of_eq ?_)
    · rw [ha]; push_cast; ring
    · rw [hb]; push_cast; ring
    · push_cast; ring

theorem log_card_le_lem_216 : ∃ C : ℝ, 1 ≤ C ∧ ∀ (w : AnalyticZeroFree.CombinatoricsGraphNs232) {Γ Φ : Type} [Fintype Γ] {m : ℕ} {S S₁ δ : ℝ},
    ConvexMeasureStruct30 S S₁ δ → ∀ (v : Node2) (T : Γ → Φ × Fin (m + 1) → ℤ) (σ : ℝ), 1 ≤ σ → σ ≤ S₁ →
    Real.log (Fintype.card Γ) ≤ σ ^ 2 →
    C * (m + 1) * σ * (1 + Real.log (σ / δ)) ≤ S₁ →
    C * (m + 1) * S₁ ^ 6 * Real.log S ≤ S / 10 ^ 9 →
    WittSubspaceNs42 (convexMeasureDef_10 (w := w) m v T) (C * (m + 1) * σ * (1 + Real.log (σ / δ)))
            (C * (m + 1) * S₁ ^ 6 * Real.log S) (C * (m + 1) * δ) ∧
      coreArithmeticDef_414 (convexMeasureDef_10 (w := w) m v T) ≤ m * σ := by
  refine ⟨21, by norm_num, ?_⟩
  intro w Γ Φ _ m S S₁ δ hr v T σ hσ h_step_hyp_15786 hH hR hD
  have hS₁ := hr.prop_fld_2148
  have prop_fld_1244 : 0 < δ := lt_of_lt_of_le (one_div_pos.mpr (by linarith)) hr.prop_fld_1112
  have hL : 0 ≤ Real.log (σ / δ) :=
    Real.log_nonneg ((one_le_div prop_fld_1244).mpr (le_trans hr.prop_fld_2226 hσ))
  have h_log_hyp_372 : 0 ≤ Real.log S := Real.log_nonneg (by linarith [hr.prop_fld_1016])
  have polynomial_rings_eq_lem_496 : 0 ≤ S₁ ^ 6 * Real.log S := mul_nonneg (by positivity) h_log_hyp_372
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hA : 20 * σ * (1 + Real.log (σ / δ)) + 1 ≤ 21 * σ * (1 + Real.log (σ / δ)) := by nlinarith
  have ha0 : 0 ≤ 20 * σ * (1 + Real.log (σ / δ)) + 1 := by positivity
  have matrix_linear_mem_lem_2736 : (m : ℝ) * (20 * σ * (1 + Real.log (σ / δ)) + 1) ≤ 21 * (m + 1) * σ * (1 + Real.log (σ / δ)) := by
    have h_ne_zero_hyp_1368 : 0 ≤ 21 * σ * (1 + Real.log (σ / δ)) := by positivity
    nlinarith
  have hmb : (m : ℝ) * (S₁ ^ 6 * Real.log S) ≤ 21 * (m + 1) * S₁ ^ 6 * Real.log S := by nlinarith
  have hacc := core_arithmetic_prop_of_log_card_lem_12 (w := w) hr v T hσ h_step_hyp_15786 hH rfl rfl ha0 polynomial_rings_eq_lem_496 m (matrix_linear_mem_lem_2736.trans hR) (hmb.trans hD)
  refine ⟨?_, ?_⟩
  · intro X hX
    rw [core_arithmetic_prop_lem_1770, ← core_arithmetic_prop_lem_3470 (w := w) v T X hX m]
    refine witt_subspace_prop_lem_1006 hacc matrix_linear_mem_lem_2736 hmb ?_ X hX
    nlinarith
  · by_cases hex : ∃ X : towerBound → Γ, MatrixLinearNs1134 X
    · obtain ⟨X, hX⟩ := hex
      rw [matrix_linear_exists_lem_1344 _ X hX, core_arithmetic_prop_lem_1770]
      calc norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 (Finset.range m) fun i => IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsCoreArithmeticLePred162 v T i (X o))
          ≤ ∑ i ∈ Finset.range m, norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 fun o => IsCoreArithmeticLePred162 v T i (X o)) :=
            sum_le_lem_1500 _ _
        _ ≤ ∑ _i ∈ Finset.range m, σ := Finset.sum_le_sum fun i _ =>
            core_arithmetic_le_lem_2918 (core_arithmetic_eq_lem_5964 v T i hX.1) (by linarith) (core_arithmetic_le_of_log_card_lem_2 v T i hH X hX)
        _ = m * σ := by simp
    · unfold coreArithmeticDef_414
      rw [dif_neg hex]
      exact mul_nonneg hm0 (by linarith)

end MatrixLinearTransportNs

end ArtinDedekindLSeries.Base.CoreArithmeticClassesNs
