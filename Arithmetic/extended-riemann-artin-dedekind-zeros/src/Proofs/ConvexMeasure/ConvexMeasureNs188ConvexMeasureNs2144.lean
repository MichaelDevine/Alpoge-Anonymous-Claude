module
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureNs804
public import Proofs.ConvexMeasure.ConvexMeasureNs2076ConvexMeasureEqPart3
public import Proofs.ConvexMeasure.ConvexMeasureNs2076InfPlaceFinrank

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs188
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} {r n : ℕ}

structure ConvexMeasureNs2144 (S : WittSubspaceNs1120 D) (n : ℕ) (σ : AbsAbsStruct r) (Z : towerBound → Fin (r + 1) → ZMod (p ^ n)) {J : Type}
    (y : J → AbsAbsStruct r) (δ : ℝ) where
  η : CurveReduction p W.M
  convex_measure_eq_lem_2858 : η.ConvexMeasureNs310
  prop_fld_542 : ∀ s : OnePoint (AlgClosureLoc6 p), ConvexMeasureConeNs2 Z (η.convex_measure_eq_lem_120 s)
  zmod_le_fld_6 : ∀ v : Node2, dist (η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (v.IsSubmoduleIffPred p))) (IsAbsZmodPropPred8 S n σ Z v) ≤ δ
  pos : ∀ u : W.M.F, ConvexMeasureNs956 u → 0 ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) η
  neg : ∀ B : WittSubspaceNs122, -sumPrimeDef_8 p n σ - δ ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (B.mvpoly_poly_eq_lem_14 W)) η
  matrix_linear_le_lem_882 : η.matrix_linear_le_lem_12 ≤ sumPrimeDef_10 p n σ + δ
  gen : ∀ j, ConvexMeasureNs1216 p (y j) → ∀ v : Node2, primePrimeDef_12 p n (y j) σ - δ ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ (IsAbsZmodPropPred8 S n (y j) Z v)) η
  con : ∀ j, (∀ (i : Fin r) (l : ℕ), ∀ μ ∈ matrix_linear_eq_lem_80 p, (∃ i' l', σ i' l' μ ≠ 0) →
      y j i.castSucc l μ ≤ y j i.succ l μ + μ.toNNReal) →
    ∀ v : Node2, (v = none → ConvexMeasureNs1216 p (y j)) →
      primeSumPrimeDef p n (y j) σ - δ ≤ ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (v.IsSubmoduleIffPred p)) (IsAbsZmodPropPred8 S n (y j) Z v) η

variable (S : WittSubspaceNs1120 D) {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)} {σ : AbsAbsStruct r}

def ConvexMeasureNs2144.schemesCurvesDef_140 {J : Type} {y : J → AbsAbsStruct r} {δ : ℝ} (c : ConvexMeasureNs804 S n σ Z y δ) :
    ConvexMeasureNs2144 S n σ Z y δ :=
  ⟨c.η, c.convex_measure_eq_lem_2858, c.prop_fld_542, c.zmod_le_fld_6, c.pos, c.neg, c.matrix_linear_le_lem_882, c.gen, c.con⟩

theorem convex_measure_nonempty_lem_18 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (hσ : IsConvexMeasureEqPred56 n σ)
    (h_step_hyp_6148 : IsConvexMeasureLePred148 p σ) {J : Type} [Fintype J] (y : J → AbsAbsStruct r) (hy : ∀ j, IsConvexMeasureEqPred56 n (y j)) {δ : ℝ}
    (hδ : 0 < δ) : Nonempty (ConvexMeasureNs2144 S n σ Z y δ) := by
  exact (ConvexMeasureNs2076.convex_measure_nonempty_lem_2 S hW hn IsConvexMeasureExistsPred82 hσ h_step_hyp_6148 y hy hδ).map (ConvexMeasureNs2144.schemesCurvesDef_140 S)

theorem convex_measure_prop_of_zmod_lem_280 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (hσ : IsConvexMeasureEqPred56 n σ)
    (h_step_hyp_6148 : IsConvexMeasureLePred148 p σ) (N : Finset (OnePoint (ZMod p))) (y y₀ : OnePoint (ZMod p) → AbsAbsStruct r)
    (hy : ∀ v, IsConvexMeasureEqPred56 n (y v)) (hy₀ : ∀ v, IsConvexMeasureEqPred56 n (y₀ v)) (h_step_hyp_33060 : ∀ v, ConvexMeasureNs1216 p (y₀ v))
    (val_fld_2332 : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ matrix_linear_eq_lem_80 p, (∃ i' l', σ i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + μ.toNNReal)
    (ℓ h_prime_hyp : OnePoint (ZMod p) → Node2) (hℓ : ∀ v, (ℓ v).IsSubmoduleIffPred p = v) (h_ne_zero_hyp_1496 : ∀ v, (h_prime_hyp v).IsSubmoduleIffPred p = v)
    (h_step_hyp_41434 : ∀ v, ℓ v = none → ConvexMeasureNs1216 p (y v)) (u : OnePoint (ZMod p) → W.M.F) (hu : ∀ v, ConvexMeasureNs956 (u v))
    (s : Node2) :
    ∑ v ∈ N, (primeSumPrimeDef p n (y v) σ + primePrimeDef_12 p n (y₀ v) σ) - sumPrimeDef_10 p n σ ≤
      tensorLiouvilleDef_126 (zmodDef_6 p N (fun v => IsAbsZmodPropPred8 S n (y v) Z (ℓ v) ⊞₂ IsAbsZmodPropPred8 S n (y₀ v) Z (h_prime_hyp v) ⊞₂ u v) (s.IsSubmoduleIffPred p))
        (IsAbsZmodPropPred8 S n σ Z s) := by
  classical
  set z : OnePoint (ZMod p) → W.M.F :=
    fun v => IsAbsZmodPropPred8 S n (y v) Z (ℓ v) ⊞₂ IsAbsZmodPropPred8 S n (y₀ v) Z (h_prime_hyp v) ⊞₂ u v with hz
  set L : ℝ := ∑ v ∈ N, (primeSumPrimeDef p n (y v) σ + primePrimeDef_12 p n (y₀ v) σ) - sumPrimeDef_10 p n σ with hL
  set hh : W.M.F := zmodDef_6 p N z (s.IsSubmoduleIffPred p) with h_step_hyp_32114
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hK : 0 < 2 * (N.card : ℝ) + 1 + norm_integral_eq_of_measurable_lem hh := by
    have := convex_measure_eq_zero_lem_728 hh; have := (Nat.cast_nonneg N.card : (0 : ℝ) ≤ N.card); linarith
  set δ : ℝ := ε / (2 * (N.card : ℝ) + 1 + norm_integral_eq_of_measurable_lem hh) with h_step_hyp_59250
  have hδ : 0 < δ := div_pos hε hK
  have h_le_hyp_11792 : (2 * (N.card : ℝ) + 1 + norm_integral_eq_of_measurable_lem hh) * δ = ε := by
    rw [h_step_hyp_59250]; field_simp
  let polynomialRingsDef_766 : OnePoint (ZMod p) ⊕ OnePoint (ZMod p) → AbsAbsStruct r := Sum.elim y y₀
  have h_step_hyp_19990 : ∀ j, IsConvexMeasureEqPred56 n (polynomialRingsDef_766 j) := by
    rintro (v | v)
    · exact hy v
    · exact hy₀ v
  obtain ⟨c⟩ := convex_measure_nonempty_lem_18 S hW hn IsConvexMeasureExistsPred82 hσ h_step_hyp_6148 polynomialRingsDef_766 h_step_hyp_19990 hδ
  have hinj : Function.Injective (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) := (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p).injective
  set N' : Finset (OnePoint (AlgClosureLoc6 p)) := N.map (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) with hN'
  set z' : OnePoint (AlgClosureLoc6 p) → W.M.F := fun w => z (Function.invFun (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p) w) with hz'
  have h_eq_hyp_7932 : ∀ v, z' (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) = z v := fun v => by
    simp only [hz']
    rw [Function.leftInverse_invFun hinj v]
  have coreArithmeticDef_2740 : ∀ v ∈ N, primeSumPrimeDef p n (y v) σ + primePrimeDef_12 p n (y₀ v) σ - 2 * δ ≤
      ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (z v) c.η := by
    intro v _
    have h1 := c.con (Sum.inl v) (val_fld_2332 v) (ℓ v) (h_step_hyp_41434 v)
    have h2 := c.gen (Sum.inr v) (h_step_hyp_33060 v) (h_prime_hyp v)
    have h3 := c.pos (u v) (hu v)
    rw [hℓ v] at h1
    have h4 := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 (ξ := c.η) (s := linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (z := IsAbsZmodPropPred8 S n (y v) Z (ℓ v))
      (z' := IsAbsZmodPropPred8 S n (y₀ v) Z (h_prime_hyp v))
    have h5 := ConvexMeasureNs1422.matrix_linear_le_of_tendsto_lem_6 (ξ := c.η) (s := linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v)
      (z := IsAbsZmodPropPred8 S n (y v) Z (ℓ v) ⊞₂ IsAbsZmodPropPred8 S n (y₀ v) Z (h_prime_hyp v)) (z' := u v)
    simp only [polynomialRingsDef_766, Sum.elim_inl, Sum.elim_inr] at h1 h2
    simp only [hz]
    linarith
  have h_step_hyp_31798 : L - (2 * (N.card : ℝ) + 1) * δ ≤ ConvexMeasureNs1422.PolynomialRingsLemmasNs N' z' c.η := by
    have hsum : ∑ v ∈ N, (primeSumPrimeDef p n (y v) σ + primePrimeDef_12 p n (y₀ v) σ - 2 * δ) ≤
        ∑ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (z v) c.η := Finset.sum_le_sum coreArithmeticDef_2740
    have h_step_hyp_47186 : ConvexMeasureNs1422.PolynomialRingsLemmasNs N' z' c.η = ∑ v ∈ N, ConvexMeasureNs1422.convex_measure_le_lem_46 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p v) (z v) c.η - c.η.matrix_linear_le_lem_12 := by
      simp only [ConvexMeasureNs1422.PolynomialRingsLemmasNs, hN', Finset.sum_map, h_eq_hyp_7932]
    rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at hsum
    have matrix_linear_eq_lem_5466 := c.matrix_linear_le_lem_882
    rw [h_step_hyp_47186, hL]
    linarith
  have hle := (convex_measure_eq_lem_3984 p N' z').le c.η c.convex_measure_eq_lem_2858
  have h_step_hyp_26934 := ConvexMeasureNs1422.convex_measure_le_lem_186 (ξ := c.η) (η := submoduleDef p N' z') (s := linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (s.IsSubmoduleIffPred p))
  have hCf : (submoduleDef p N' z').convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (s.IsSubmoduleIffPred p)) = hh := by
    rw [convex_measure_eq_lem_6696]; rfl
  rw [hCf] at h_step_hyp_26934
  have h_step_hyp_47996 := c.zmod_le_fld_6 s
  have hlip := abs_le_lem_896 hh (c.η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (s.IsSubmoduleIffPred p))) (IsAbsZmodPropPred8 S n σ Z s)
  rw [convex_measure_eq_lem_500 hh, convex_measure_eq_lem_500 hh] at hlip
  have h_eq_hyp_7488 := (abs_le.1 hlip).2
  have hm : norm_integral_eq_of_measurable_lem hh * dist (c.η.convex_measure_eq_lem_120 (linear_recurrence_le_lem (K := AlgClosureLoc6 p) p (s.IsSubmoduleIffPred p))) (IsAbsZmodPropPred8 S n σ Z s) ≤ norm_integral_eq_of_measurable_lem hh * δ :=
    mul_le_mul_of_nonneg_left h_step_hyp_47996 (convex_measure_eq_zero_lem_728 _)
  rw [convex_measure_eq_lem_500]
  nlinarith [h_le_hyp_11792]


theorem sum_le_lem_1434 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) (hσ : IsConvexMeasureEqPred56 n σ)
    (h_step_hyp_6148 : IsConvexMeasureLePred148 p σ) {g : ℝ} (hg : 1 ≤ g) (h_step_hyp_47366 : IsPrimeLePred16 p (fun μ => (g * μ).toNNReal) σ)
    {J : Type} [Fintype J] (y : J → AbsAbsStruct r) (hy : ∀ j, IsConvexMeasureEqPred56 n (y j)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c : ConvexMeasureNs2144 S n σ Z y δ, ∀ u : W.M.F,
      (p : ℝ)⁻¹ * ∑ v ∈ Finset.range p, tensorLiouvilleDef_126 u (zmodZmodDef_46 S n σ Z v) -
          norm_integral_eq_of_measurable_lem u * (√(2 * g * sumPrimeDef_10 p n σ / p) + δ) ≤ tensorLiouvilleDef_126 (ConvexMeasureNs1422.IsAbelianHeightsLePred24 _ u) c.η := by
  classical
  have h_lt_hyp_1018 : (0 : ℝ) < g := by linarith
  set g' : ℝ≥0 := g.toNNReal with hg'
  have h_step_hyp_26652 : (g' : ℝ) = g := Real.coe_toNNReal g h_lt_hyp_1018.le
  have h_eq_hyp_5572 : g' ≠ 0 := by
    intro h0; rw [h0] at h_step_hyp_26652; simp at h_step_hyp_26652; linarith
  set t : ℝ≥0 := g'⁻¹ with ht
  have core_arithmetic_eq_lem_3266 : t * g' = 1 := inv_mul_cancel₀ h_eq_hyp_5572
  have h_norm_le_hyp_128 : (t : ℝ) = g⁻¹ := by rw [ht, NNReal.coe_inv, h_step_hyp_26652]
  have h_abs_lt_hyp_28 : IsConvexMeasureEqPred56 n (t • σ) := fun i => by
    obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := hσ i
    refine ⟨fun m => (hm m).const_smul t, ⟨t * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hB m μ
    · simp only [Pi.smul_apply, smul_eq_mul]; gcongr; exact hd m μ
    · funext μ; simp only [Pi.smul_apply, smul_eq_mul, hz m hm', Pi.zero_apply, mul_zero]
  have h_step_hyp_60368 : ∀ (i : Fin r) (l : ℕ), ∀ μ ∈ matrix_linear_eq_lem_80 p, (∃ i' l', σ i' l' μ ≠ 0) →
      (t • σ) i.castSucc l μ ≤ (t • σ) i.succ l μ + μ.toNNReal := by
    intro i l μ hμ _
    have h : σ i.castSucc l μ ≤ σ i.succ l μ + (g * μ).toNNReal := h_step_hyp_47366 i l μ hμ
    simp only [Pi.smul_apply, smul_eq_mul]
    have hgm : (g * μ).toNNReal = g' * μ.toNNReal := by
      rw [hg', Real.toNNReal_mul h_lt_hyp_1018.le]
    rw [hgm] at h
    calc t * σ i.castSucc l μ ≤ t * (σ i.succ l μ + g' * μ.toNNReal) := by gcongr
      _ = t * σ i.succ l μ + μ.toNNReal := by rw [mul_add, ← mul_assoc, core_arithmetic_eq_lem_3266, one_mul]
  set G : ℝ := primeSumPrimeDef p n σ σ with hG
  have h_step_hyp_55716 : ∀ v : Node2, norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n σ Z v) ^ 2 = G := fun v => by
    rw [← convex_measure_eq_zero_lem_266, convex_measure_eq_lem_1360 S hσ hσ IsConvexMeasureExistsPred82 v]
  have h_ne_zero_hyp_1506 : 0 ≤ G := by rw [← h_step_hyp_55716 none]; positivity
  set A : ℝ := √G with hA
  have h_ne_zero_hyp_1368 : 0 ≤ A := Real.sqrt_nonneg _
  have hnA : ∀ v : Node2, norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n σ Z v) = A := fun v => by
    rw [hA, ← h_step_hyp_55716 v, Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)]
  set C : ℝ := 2 * g / p + 2 * g + 2 * A + 1 with hC
  have val_fld_5594 : 0 < C := by
    have : 0 ≤ 2 * g / p := div_nonneg (by linarith) (Nat.cast_nonneg p)
    rw [hC]; linarith
  set δ' : ℝ := min 1 (min δ (δ ^ 2 / C)) with prop_fld_1140
  have val_fld_4130 : 0 < δ' := lt_min one_pos (lt_min hδ (div_pos (pow_pos hδ 2) val_fld_5594))
  have h_le_hyp_926 : δ' ≤ 1 := min_le_left _ _
  have h_step_hyp_56306 : δ' ≤ δ := (min_le_right _ _).trans (min_le_left _ _)
  have h_step_hyp_6638 : δ' * C ≤ δ ^ 2 := by
    have h : δ' ≤ δ ^ 2 / C := (min_le_right _ _).trans (min_le_right _ _)
    calc δ' * C ≤ δ ^ 2 / C * C := by gcongr
      _ = δ ^ 2 := div_mul_cancel₀ _ val_fld_5594.ne'
  let polynomialRingsDef_766 : Option J → AbsAbsStruct r := fun o => o.elim (t • σ) y
  have h_step_hyp_19990 : ∀ j, IsConvexMeasureEqPred56 n (polynomialRingsDef_766 j) := by
    rintro (_ | j)
    · exact h_abs_lt_hyp_28
    · exact hy j
  obtain ⟨c⟩ := ConvexMeasureNs2076.convex_measure_nonempty_lem_2 S hW hn IsConvexMeasureExistsPred82 hσ h_step_hyp_6148 polynomialRingsDef_766 h_step_hyp_19990 val_fld_4130
  exact ⟨ConvexMeasureNs2144.schemesCurvesDef_140 S (c.core_arithmetic_prop_of_inj_lem S some (fun _ => rfl) h_step_hyp_56306), fun u =>
    ConvexMeasureNs2076.inf_place_finrank_le_of_ideal_norm_lem_2 S IsConvexMeasureExistsPred82 hσ c none rfl h_abs_lt_hyp_28 h_step_hyp_60368 h_lt_hyp_1018 h_norm_le_hyp_128 h_ne_zero_hyp_1368 hnA val_fld_4130 h_le_hyp_926 hδ h_step_hyp_6638 u⟩

end ArtinDedekindLSeries.ConvexMeasureNs188
