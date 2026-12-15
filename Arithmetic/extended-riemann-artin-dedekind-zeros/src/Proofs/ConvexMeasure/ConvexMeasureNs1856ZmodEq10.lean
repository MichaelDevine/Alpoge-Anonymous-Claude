module
public import Proofs.ConvexMeasure.ConvexMeasureNs1856ZmodZmod142
public import Proofs.ConvexMeasure.ConvexMeasureNs188PrimeZmod50
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.MatrixLinear.ConvexMeasureNs188SumMem1672
public import Proofs.ConvexMeasure.ConvexMeasureNs1856MeasurableEq218
public import Proofs.ConvexMeasure.ConeMatrixLinear314
public import Proofs.MatrixLinear.CoreArithmeticNs962ZmodEq400Part2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1856
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} {r n : ℕ}

private theorem zmod_eq_lem_10 (x : ZMod (p ^ 1)) :
    zmodZmodDef_58 p 0 x = ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) x := by
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  unfold zmodZmodDef_58
  rw [ZMod.castHom_apply, pow_zero, Nat.div_one, ZMod.cast_eq_val]

private theorem sum_zmod_eq_lem_32 (a : Fin (r + 1) → ZMod (p ^ 1)) (e : towerBound → Fin (r + 1) → ZMod p) :
    zmodZmodDef_18 0 a (fun α ω => ((e ω α).cast : ZMod (p ^ 1))) =
      fun ω => ∑ α, ZMod.castHom (dvd_pow_self p one_ne_zero) (ZMod p) (a α) * e ω α := by
  funext ω
  simp only [zmodZmodDef_18, matrix_linear_prop_of_mvpoly_poly_lem_16, Function.comp_apply, AnalyticZeroFree.Cone.ConvexMeasureNs218.zmod_le_lem_12 le_rfl]
  simp only [zmod_eq_lem_10]

private theorem zmod_eq_lem_822 {e : towerBound → Fin (r + 1) → ZMod p} (he : MatrixLinearNs1134 e) :
    MatrixLinearNs1134 fun ω α => ((e ω α).cast : ZMod (p ^ 1)) := by
  have h : p ^ 1 ∣ p := by rw [pow_one]
  have coeff_ne_zero_of_val_lem : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  refine he.comp (convex_measure_prop_of_surj_lem_8 ((ZMod.castHom h (ZMod (p ^ 1))).toAddMonoidHom.compLeft (Fin (r + 1))) ?_)
  intro q
  refine ⟨fun α => ((q α).val : ZMod p), ?_⟩
  funext α
  have : NeZero (p ^ 1) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  show ZMod.castHom h (ZMod (p ^ 1)) (((q α).val : ZMod p)) = q α
  rw [map_natCast, ZMod.natCast_zmod_val]

omit [Fact p.Prime] in
private theorem convex_measure_lt_lem_114 (f : ℝ → ℝ≥0) : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (AnalyticZeroFree.core_arithmetic_prop_lem_2 p f) = AnalyticZeroFree.core_arithmetic_prop_lem_2 p f := by
  unfold AnalyticZeroFree.core_arithmetic_prop_lem_2
  rw [Set.indicator_indicator, Set.inter_self]

omit [W.IsDense] in
private theorem convex_measure_eq_of_zmod_lem_286 (S : WittSubspaceNs1120 D) (n : ℕ) (a : ℕ → ℝ → ℝ≥0) (E : towerBound → ZMod (p ^ n)) :
    AnalyticZeroFree.primeZmodDef_20 S n (fun m => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (a m)) E = AnalyticZeroFree.primeZmodDef_20 S n a E := by
  unfold AnalyticZeroFree.primeZmodDef_20
  congr 1
  funext m
  congr 1
  funext μ
  unfold AnalyticZeroFree.core_arithmetic_prop_lem_2
  by_cases h : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p
  · simp [Set.indicator_of_mem h]
  · simp [Set.indicator_of_notMem h]
private theorem convex_measure_eq_of_matrix_zmod_lem_10 (S : WittSubspaceNs1120 D) {E : Fin (r + 1) → towerBound → ZMod (p ^ (0 + 1))} (hE : MatrixLinearNs1134 fun ω α => E α ω)
    (g : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ (0 + 1)))) (hg : IsUnit g)
    (γ : Fin (r + 1) → ℕ → ℝ → ℝ≥0) (hγ : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 1 (γ α)) :
    MatrixLinearNs370.MatrixLinearExpansionNs (zmodDef_30 W (0 + 1) E) (core_arithmetic_prop_lem_1546 Finset.univ fun α => AnalyticZeroFree.primeZmodDef_20 S 1 (γ α) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E))
      (core_arithmetic_prop_lem_1546 Finset.univ fun α => D.zmod_eq_of_measurable_lem_2 (AnalyticZeroFree.core_arithmetic_prop_lem_2 p (γ α 0)) (zmodZmodDef_18 0 (g α) E)) := by
  have hp : 3 ≤ p := le_trans (by norm_num) S.val_fld_5902
  have hl : ∀ α, MatrixLinearNs1134 (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E) := by
    intro α
    exact ((convex_measure_iff_lem_316 (E := fun α ω => matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E ω)).1 (CoreArithmeticNs962.sum_zmod_eq_lem_24 hE hg)).1 α
  have hx : ∀ α, MatrixLinearNs370.ConvexMeasureConeNs2 (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E) (AnalyticZeroFree.primeZmodDef_20 S 1 (γ α) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E)) := fun α =>
    AnalyticZeroFree.Cone.ConvexMeasureNs218.convex_measure_prop_of_zmod_lem_258 S (hγ α) (hl α)
  have h_step_hyp_47996 : ∀ α, MatrixLinearNs370.MatrixLinearExpansionNs (matrixDerivDef_4 W (0 + 1) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E)) (AnalyticZeroFree.primeZmodDef_20 S 1 (γ α) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E))
      (convexMeasureDef_818 D (0 + 1) (fun i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (γ α i)) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E)) := fun α =>
    AnalyticZeroFree.Cone.convex_measure_eq_lem_6038 S (hγ α) (hl α)
  have key := artin_galois_eq_lem_7100 hE g hg (fun α i => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (γ α i)) (fun α i => AnalyticZeroFree.Cone.ConvexMeasureNs218.convex_measure_eq_lem_7328 (hγ α) i)
    (fun α => AnalyticZeroFree.primeZmodDef_20 S 1 (γ α) (matrix_linear_prop_of_mvpoly_poly_lem_16 (g α) E)) hx h_step_hyp_47996 hp
  simpa only [zero_add, Finset.range_one, convex_measure_mem_lem_64] using key

private theorem zmod_eq_lem_1062 (S : WittSubspaceNs1120 D) {e : towerBound → Fin (r + 1) → ZMod p} (he : MatrixLinearNs1134 e) (a : AbsAbsStruct r)
    (ha : ∀ α, AnalyticZeroFree.ConvexMeasureNs1910 1 (a α)) (w : Node2) :
    MatrixLinearNs370.MatrixLinearExpansionNs (zmodDef_30 W (0 + 1) fun α ω => ((e ω α).cast : ZMod (p ^ (0 + 1))))
      (IsAbsZmodPropPred8 S 1 a (fun ω α => ((e ω α).cast : ZMod (p ^ 1))) w) (absZmodZmodDef D (fun i => a i 0) e w) := by
  have hE := zmod_eq_lem_822 (r := r) he
  cases w with
  | none =>
    have key := convex_measure_eq_of_matrix_zmod_lem_10 S hE 1 isUnit_one (a ∘ Fin.rev) (fun α => ha _)
    convert key using 2
    · simp only [IsAbsZmodPropPred8, zmodDef_228, AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem]
      congr 1
      funext α
      congr 1
      funext ω
      simp [matrix_linear_prop_of_mvpoly_poly_lem_16, Matrix.one_apply]
    · simp only [absZmodZmodDef]
      congr 1
      funext α
      congr 1
      rw [sum_zmod_eq_lem_32]
      funext ω
      simp [Matrix.one_apply]
  | some u =>
    have hg : IsUnit (matrixDef_820 r ((u : ZMod (p ^ (0 + 1))))) :=
      (Matrix.isUnit_iff_isUnit_det _).2 (by rw [poly_matrix_det_eq_lem]; exact isUnit_one)
    have key := convex_measure_eq_of_matrix_zmod_lem_10 S hE _ hg a ha
    convert key using 2
    · simp only [IsAbsZmodPropPred8, zmodZmodDef_46, AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem]
      congr 1
    · simp only [absZmodZmodDef]
      congr 1
      funext α
      congr 1
      rw [sum_zmod_eq_lem_32]
      funext ω
      simp only [sumDef_528, Matrix.mulVec, dotProduct, matrixDef_820, map_mul, map_pow, map_natCast, map_intCast]

private def IsZmodEqPred8 (p r : ℕ) (ω c : ℝ → ℝ≥0) : AbsAbsStruct r :=
  fun i m => AnalyticZeroFree.core_arithmetic_prop_lem_2 p (primeZmodDef_50 r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 ω) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 c) i m)

private theorem convex_measure_eq_of_zmod_lem_50 (S : WittSubspaceNs1120 D) (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {e : towerBound → Fin (r + 1) → ZMod p}
    (he : MatrixLinearNs1134 e) {Δ : Type} {Z' : towerBound → Δ} (h_eq_hyp_5036 : Indep e Z') (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, ConvexMeasureNs1140 p (ω v)) (hc : ∀ v, ConvexMeasureNs1140 p (c v))
    (ℓ : OnePoint (ZMod p) → Node2) (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z' (y v)) (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => absZmodZmodDef D (absZmodDef_30 r (ω v) (c v)) e (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      primeZmodDef_44 p r N (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v)) (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v)) 0 +
        norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2 := by
  set Z : towerBound → Fin (r + 1) → ZMod (p ^ 1) := fun ω α => ((e ω α).cast : ZMod (p ^ 1)) with h_step_hyp_32496
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z := zmod_eq_lem_822 he
  have h_step_hyp_33460 : ∀ ω α, zmodZmodDef_58 p 0 (Z ω α) = e ω α := fun ω α => AnalyticZeroFree.Cone.ConvexMeasureNs218.zmod_le_lem_12 le_rfl _
  have h_step_hyp_33202 : Indep Z Z' := h_eq_hyp_5036.mono (fun ω ω' h => by simp only [h_step_hyp_32496, h]) (fun _ _ h => h)
  have h_step_hyp_47430 : MeasurableSet (PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p) := by rw [hW.1 p]; exact measurableSet_Ioo
  have hT : ∀ v, IsConvexMeasureEqPred56 1 (IsZmodEqPred8 p r (ω v) (c v)) := by
    intro v i
    obtain ⟨h_step_hyp_21184, h_step_hyp_22434, h_le_hyp_7700⟩ := hω v
    obtain ⟨matrix_eq_lem_588, MatrixLinearNs2072, hBc⟩ := hc v
    refine ⟨fun m => ?_, ⟨r * h_step_hyp_22434 + MatrixLinearNs2072, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · refine Measurable.indicator ?_ h_step_hyp_47430
      unfold primeZmodDef_50 AnalyticZeroFree.Cone.IsPrimeZmodLtPred4
      split_ifs
      · exact (h_step_hyp_21184.const_smul _).add matrix_eq_lem_588
      · exact (measurable_const.const_smul _).add measurable_const
    · unfold IsZmodEqPred8 AnalyticZeroFree.core_arithmetic_prop_lem_2
      by_cases h : μ ∈ PlacedTensorLiouville.MatrixLinearNs1650.matrix_linear_eq_lem_80 p
      · rw [Set.indicator_of_mem h]
        have hμ : μ ∈ Set.Ico 1 (p : ℝ) := by
          rw [hW.1 p] at h
          exact ⟨h.1.le, h.2⟩
        have h1 : ω v μ ≤ h_step_hyp_22434 := h_le_hyp_7700 ⟨μ, hμ, rfl⟩
        have h2 : c v μ ≤ MatrixLinearNs2072 := hBc ⟨μ, hμ, rfl⟩
        unfold primeZmodDef_50 AnalyticZeroFree.Cone.IsPrimeZmodLtPred4
        split_ifs
        · rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
          have hri : ((r - (i : ℕ) : ℕ) : ℝ≥0) ≤ r := by exact_mod_cast Nat.sub_le r i
          exact add_le_add (mul_le_mul hri h1 (by positivity) (by positivity)) h2
        · simp
      · rw [Set.indicator_of_notMem h]
        positivity
    · unfold IsZmodEqPred8 AnalyticZeroFree.core_arithmetic_prop_lem_2 primeZmodDef_50 AnalyticZeroFree.Cone.IsPrimeZmodLtPred4
      simp
    · unfold IsZmodEqPred8 AnalyticZeroFree.core_arithmetic_prop_lem_2 primeZmodDef_50 AnalyticZeroFree.Cone.IsPrimeZmodLtPred4
      have : ¬ m < 1 := by omega
      simp [this]
  have h_exists_hyp_210 : ∀ v, IsAbsZmodPropPred8 S 1 (primeZmodDef_50 r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v)) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v))) Z (ℓ v) =
      IsAbsZmodPropPred8 S 1 (IsZmodEqPred8 p r (ω v) (c v)) Z (ℓ v) := by
    intro v
    cases ℓ v with
    | none =>
      simp only [IsAbsZmodPropPred8, zmodDef_228, AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem, Function.comp_apply]
      congr 1
      funext α
      exact (convex_measure_eq_of_zmod_lem_286 S 1 _ _).symm
    | some u =>
      simp only [IsAbsZmodPropPred8, zmodZmodDef_46, AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem]
      congr 1
      funext α
      exact (convex_measure_eq_of_zmod_lem_286 S 1 _ _).symm
  have h_step_hyp_50300 : ∀ v, absZmodZmodDef D (absZmodDef_30 r (ω v) (c v)) e (ℓ v) =
      absZmodZmodDef D (fun i => IsZmodEqPred8 p r (ω v) (c v) i 0) e (ℓ v) := by
    intro v
    have artin_galois_le_lem_3434 : ∀ i, IsZmodEqPred8 p r (ω v) (c v) i 0 = AnalyticZeroFree.core_arithmetic_prop_lem_2 p (absZmodDef_30 r (ω v) (c v) i) := by
      intro i
      simp [IsZmodEqPred8, primeZmodDef_50, absZmodDef_30, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4]
    cases ℓ v with
    | none => simp only [absZmodZmodDef, artin_galois_le_lem_3434, convex_measure_lt_lem_114]
    | some u => simp only [absZmodZmodDef, artin_galois_le_lem_3434, convex_measure_lt_lem_114]
  have h_step_hyp_61088 : MatrixLinearNs1134 fun ω (α : Fin (r + 1)) => (fun α ω => Z ω α) α ω := IsConvexMeasureExistsPred82
  obtain ⟨B, hB, h_step_hyp_11636⟩ := MatrixLinearNs1134.core_arithmetic_ne_zero_lem_424 h_step_hyp_61088 h_step_hyp_33202
  obtain ⟨h_step_hyp_16826, h_eq_hyp_3362, -, -, hoff, h_step_hyp_27402⟩ := convex_measure_exists_lem_414 (W := W) h_step_hyp_61088 hB
  have hfd : ∀ x : W.M.F, ConvexMeasureConeNs2 e x → FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W 1 fun α ω => Z ω α) h_step_hyp_16826 x := by
    intro x hx
    refine h_step_hyp_27402 0 Nat.one_pos _ (hx.mono ?_)
    intro ω ω' h
    funext α
    have := congrFun h α
    simpa only [h_step_hyp_33460] using this
  have h_step_hyp_10070 : ∀ v, FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W 1 fun α ω => Z ω α) h_step_hyp_16826 (IsAbsZmodPropPred8 S 1 (IsZmodEqPred8 p r (ω v) (c v)) Z (ℓ v)) := by
    intro v
    refine hfd _ ((abs_eq_lem_228 S (hT v) IsConvexMeasureExistsPred82 (ℓ v)).mono ?_)
    intro ω ω' h
    simp only [h_step_hyp_32496, h]
  have h_witt_le_hyp : ∀ v ∈ N, FilteredRingGrading.WittSubspacePointsNs4 (zmodDef_30 W 1 fun α ω => Z ω α) h_step_hyp_16826
      (IsAbsZmodPropPred8 S 1 (IsZmodEqPred8 p r (ω v) (c v)) Z (ℓ v) ⊞₂ y v) := fun v core_arithmetic_eq_lem_15176 =>
    h_eq_hyp_3362.convex_measure_eq_lem_6714 (h_step_hyp_10070 v) (hoff _ ((hy v core_arithmetic_eq_lem_15176).IsTensorLiouvilleLtPred h_step_hyp_11636))
  have h_step_hyp_47996 : ∀ v ∈ N, MatrixLinearNs370.MatrixLinearExpansionNs (zmodDef_30 W 1 fun α ω => Z ω α)
      (absZmodZmodDef D (fun i => IsZmodEqPred8 p r (ω v) (c v) i 0) e (ℓ v) ⊞₂ y v)
      (IsAbsZmodPropPred8 S 1 (IsZmodEqPred8 p r (ω v) (c v)) Z (ℓ v) ⊞₂ y v) := by
    intro v core_arithmetic_eq_lem_15176
    have hfb := convex_measure_prop_of_zmod_lem_2 (D := D) he (γ := fun i => IsZmodEqPred8 p r (ω v) (c v) i 0)
      (fun i => by
        obtain ⟨hm, ⟨B, hB⟩, -, -⟩ := hT v i
        exact ⟨hm 0, ⟨B, by rintro _ ⟨μ, -, rfl⟩; exact hB 0 μ⟩⟩) (ℓ v)
    refine (convex_measure_le_lem_3902 h_eq_hyp_3362 (h_step_hyp_10070 v) (hoff _ ((hy v core_arithmetic_eq_lem_15176).IsTensorLiouvilleLtPred h_step_hyp_11636))
      (ConvexMeasureNs878.convex_measure_eq_lem_5956 (zmod_eq_lem_1062 S he _ (hT v) (ℓ v))) (ConvexMeasureNs878.convex_measure_eq_zero_lem_328 _ _)).2 ?_
    rw [convex_measure_eq_zero_lem_192 h_step_hyp_33202 (abs_eq_lem_548 S (hT v) IsConvexMeasureExistsPred82 (ℓ v)) (abs_eq_lem_228 S (hT v) IsConvexMeasureExistsPred82 (ℓ v)) (hy v core_arithmetic_eq_lem_15176),
      convex_measure_eq_zero_lem_192 h_eq_hyp_5036 hfb.1 hfb.2 (hy v core_arithmetic_eq_lem_15176)]
  have h1 := (card_le_of_zmod_lem_24 h_eq_hyp_3362 N h_witt_le_hyp h_step_hyp_47996 s).1
  have h2 := convex_measure_eq_of_zmod_lem_140 S hW IsConvexMeasureExistsPred82 h_step_hyp_33202 N ω c hω hc ℓ hℓ hy s
  simp only [← h_exists_hyp_210] at h1
  simp only [h_step_hyp_50300]
  exact (pow_le_pow_left₀ (convex_measure_eq_zero_lem_728 _) h1 2).trans h2


theorem convex_measure_eq_of_zmod_lem_226 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (S : WittSubspaceNs1120 D) {e : towerBound → Fin (r + 1) → ZMod p} (he : MatrixLinearNs1134 e)
    {Δ : Type} {Z' : towerBound → Δ} (h_eq_hyp_5036 : Indep e Z') (N : Finset (OnePoint (ZMod p)))
    (ω c : OnePoint (ZMod p) → ℝ → ℝ≥0) (hω : ∀ v, ConvexMeasureNs1140 p (ω v)) (hc : ∀ v, ConvexMeasureNs1140 p (c v))
    (ℓ : OnePoint (ZMod p) → Node2) (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) {y : OnePoint (ZMod p) → W.M.F}
    (hy : ∀ v ∈ N, ConvexMeasureConeNs2 Z' (y v)) (s : OnePoint (ZMod p)) :
    norm_integral_eq_of_measurable_lem (zmodDef_6 p N (fun v => absZmodZmodDef D (absZmodDef_30 r (ω v) (c v)) e (ℓ v) ⊞₂ y v) s) ^ 2 ≤
      primeZmodDef_44 p r N (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (ω v)) (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (c v)) 0 +
        norm_integral_eq_of_measurable_lem (zmodDef_6 p N y s) ^ 2 :=
  convex_measure_eq_of_zmod_lem_50 S hW he h_eq_hyp_5036 N ω c hω hc ℓ hℓ hy s

end ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs1856
