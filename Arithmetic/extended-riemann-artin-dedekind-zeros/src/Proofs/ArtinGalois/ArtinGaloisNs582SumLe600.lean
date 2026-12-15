module

public import Proofs.ArtinGalois.SchemesCurvesNs564Sum534
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.ArtinGaloisNs36ArtinGaloisEqPart2
public import Proofs.ConvexMeasure.ArtinGaloisNs1624ConvexMeasureLt
public import Proofs.ConvexMeasure.ConvexMeasureNs294ConvexMeasureNot
public import Proofs.ArtinGalois.QuantitativeZmodEventually12
public import Proofs.CoreArithmetic.PlacedTensorLiouvilleCoreArithmeticEqPart26
public import Proofs.ConvexMeasure.MatrixLinearNs370ProductsConvexMeasureEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.CombinatoricsGraph.MatrixLinearNs370ConjPart2

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs212.ArtinGaloisNs582

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field

theorem sum_le_lem_600 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {ι : Type}
    (s : Finset ι) (u v : ι → X) : dist (core_arithmetic_prop_lem_1546 s u) (core_arithmetic_prop_lem_1546 s v) ≤ ∑ i ∈ s, dist (u i) (v i) := by
  unfold core_arithmetic_prop_lem_1546
  rw [← Finset.sum_map_toList]
  induction s.toList with
  | nil => simp
  | cons i l ih =>
    simp only [List.map_cons, List.foldr_cons, List.sum_cons]
    exact (convex_measure_eq_lem_7224 _ _ _ _).trans (add_le_add le_rfl ih)

theorem artin_galois_eq_lem_2052 {K : Type} [Field K] {W : ConvexMeasureNs210 K} {Γ σ : Type} {Z : towerBound → Γ} (s : Finset σ)
    {u : σ → W.M.F} (hu : ∀ i, ConvexMeasureConeNs2 Z (u i)) : ConvexMeasureConeNs2 Z (core_arithmetic_prop_lem_1546 s u) := by
  unfold core_arithmetic_prop_lem_1546
  induction s.toList with
  | nil => intro g _; exact convex_measure_eq_zero_lem_972 g
  | cons i l ih =>
    intro g hg
    simp only [List.map_cons, List.foldr_cons]
    rw [convex_measure_eq_lem_3814, hu i g hg, ih g hg]

def matrixLinearDef_990 {ι κ : Type} (core_arithmetic_eq_lem_17920 : κ → ι) (Γ Δ : Type) :
    (κ → Γ) × (ι → Δ) ≃ ∀ b : ι, Δ × ({k // core_arithmetic_eq_lem_17920 k = b} → Γ) where
  toFun p b := (p.2 b, fun k => p.1 k.1)
  invFun g := (fun k => (g (core_arithmetic_eq_lem_17920 k)).2 ⟨k, rfl⟩, fun b => (g b).1)
  left_inv _ := rfl
  right_inv g := by
    funext b
    refine Prod.ext rfl ?_
    funext ⟨k, hk⟩
    subst hk
    rfl

def idealNormIdealDef_2 {ι κ : Type} (core_arithmetic_eq_lem_17920 : κ → ι) (Γ : Type) : (∀ b : ι, {k // core_arithmetic_eq_lem_17920 k = b} → Γ) ≃ (κ → Γ) where
  toFun g k := g (core_arithmetic_eq_lem_17920 k) ⟨k, rfl⟩
  invFun h _ k := h k.1
  left_inv g := by
    funext b ⟨k, hk⟩
    subst hk
    rfl
  right_inv _ := rfl

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem core_arithmetic_eq_lem_20798 (w : Quantitative.CombinatoricsGraphNs232 L) {x y : w.W.M.F} (hx : ConvexMeasureConeNs14 x) (hy : ConvexMeasureConeNs14 y) : ConvexMeasureConeNs14 (x ⊞₂ y) := by
  have := Quantitative.ArtinGaloisNs2768.artin_galois_prop_lem_1354 w Finset.univ ![x, y] (fun i => by fin_cases i <;> simpa)
  simpa [core_arithmetic_eq_lem_11726] using this

variable (E : SchemesCurvesNs564 L)

theorem artin_galois_eq_zero_lem_422 (f : SchemesCurvesNs564.ArtinGaloisNs950 L) (τ : L ≃ₐ[ℚ] L) (i : ℕ) (μ : ℝ) :
    E.IsSubmoduleIffPred f τ i μ = 0 ∨ E.IsSubmoduleIffPred f τ i μ = 1 := by
  by_cases h : ∃ j < E.CoreArithmeticNs2718, μ ∈ E.artinGaloisDef_566 j
  · obtain ⟨j, hj, hμ⟩ := h
    rw [SchemesCurvesNs564.ConvexMeasureNs294.convex_measure_lt_lem_32 E f hj hμ]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  · push_neg at h
    exact Or.inl (SchemesCurvesNs564.ConvexMeasureNs294.convex_measure_eq_zero_lem_172 E f h)

theorem artin_galois_eq_zero_lem_338 {f f' : SchemesCurvesNs564.ArtinGaloisNs950 L} (hd : ∀ τ j, f τ j ≠ 0 → f' τ j = 0)
    (τ : L ≃ₐ[ℚ] L) (i : ℕ) (μ : ℝ) : (E.IsSubmoduleIffPred f τ i μ : ℝ) * E.IsSubmoduleIffPred f' τ i μ = 0 := by
  by_cases h : ∃ j < E.CoreArithmeticNs2718, μ ∈ E.artinGaloisDef_566 j
  · obtain ⟨j, hj, hμ⟩ := h
    rw [SchemesCurvesNs564.ConvexMeasureNs294.convex_measure_lt_lem_32 E f hj hμ, SchemesCurvesNs564.ConvexMeasureNs294.convex_measure_lt_lem_32 E f' hj hμ]
    by_cases hf : f τ j = 0
    · simp [hf]
    · simp [hd τ j hf]
  · push_neg at h
    simp [SchemesCurvesNs564.ConvexMeasureNs294.convex_measure_eq_zero_lem_172 E f h]

theorem artin_galois_eq_zero_lem_692 (m : ℕ) {f f' : SchemesCurvesNs564.ArtinGaloisNs950 L} (hd : ∀ τ j, f τ j ≠ 0 → f' τ j = 0) :
    sumDef_634 m (E.IsSubmoduleIffPred f) (E.IsSubmoduleIffPred f') = 0 := by
  unfold sumDef_634
  refine Finset.sum_eq_zero fun τ _ => ?_
  unfold sumIntegralDef
  simp [artin_galois_eq_zero_lem_338 E hd τ]

theorem artin_galois_exists_lem_734 {κ : Type} (s : Finset κ) (f : κ → SchemesCurvesNs564.ArtinGaloisNs950 L)
    (hd : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) (τ : L ≃ₐ[ℚ] L) (j : ℕ) :
    (∀ k ∈ s, f k τ j = 0) ∨ ∃ k₀ ∈ s, ∀ k ∈ s, k ≠ k₀ → f k τ j = 0 := by
  by_cases h : ∃ k₀ ∈ s, f k₀ τ j ≠ 0
  · obtain ⟨k₀, hk₀, coeff_ne_zero_of_val_lem⟩ := h
    exact Or.inr ⟨k₀, hk₀, fun k hk h_le_hyp_916 => hd k₀ hk₀ k hk (Ne.symm h_le_hyp_916) τ j coeff_ne_zero_of_val_lem⟩
  · push_neg at h
    exact Or.inl h

theorem sum_le_lem_1398 {κ : Type} (s : Finset κ) (f : κ → SchemesCurvesNs564.ArtinGaloisNs950 L)
    (hd : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) {m : ℕ}
    (hf : ∀ k τ j, f k τ j ≤ m) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : ∑ k ∈ s, f k τ j ≤ m := by
  rcases artin_galois_exists_lem_734 s f hd τ j with h0 | ⟨k₀, hk₀, h0⟩
  · rw [Finset.sum_eq_zero h0]
    exact Nat.zero_le _
  · rw [Finset.sum_eq_single k₀ h0 (fun h => absurd hk₀ h)]
    exact hf _ _ _

theorem sum_mem_lem_1072 {κ : Type} (s : Finset κ) (f : κ → SchemesCurvesNs564.ArtinGaloisNs950 L)
    (hd : ∀ k ∈ s, ∀ k' ∈ s, k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) :
    E.IsSubmoduleIffPred (fun τ j => ∑ k ∈ s, f k τ j) = ∑ k ∈ s, E.IsSubmoduleIffPred (f k) := by
  funext τ i μ
  simp only [Finset.sum_apply]
  by_cases h : ∃ j < E.CoreArithmeticNs2718, μ ∈ E.artinGaloisDef_566 j
  · obtain ⟨j, hj, hμ⟩ := h
    rw [SchemesCurvesNs564.ConvexMeasureNs294.convex_measure_lt_lem_32 E _ hj hμ,
      Finset.sum_congr rfl fun k _ => SchemesCurvesNs564.ConvexMeasureNs294.convex_measure_lt_lem_32 E (f k) hj hμ]
    rcases artin_galois_exists_lem_734 s f hd τ j with h0 | ⟨k₀, hk₀, h0⟩
    · rw [Finset.sum_eq_zero h0, Finset.sum_eq_zero fun k hk => by simp [h0 k hk]]
      simp
    · rw [Finset.sum_eq_single k₀ h0 (fun h => absurd hk₀ h),
        Finset.sum_eq_single k₀ (fun k hk h_le_hyp_916 => by simp [h0 k hk h_le_hyp_916]) (fun h => absurd hk₀ h)]
  · push_neg at h
    rw [SchemesCurvesNs564.ConvexMeasureNs294.convex_measure_eq_zero_lem_172 E _ h]
    exact (Finset.sum_eq_zero fun k _ => SchemesCurvesNs564.ConvexMeasureNs294.convex_measure_eq_zero_lem_172 E (f k) h).symm

end ArtinDedekindLSeries.ArtinGaloisNs212.ArtinGaloisNs582

namespace ArtinDedekindLSeries.ArtinGaloisNs212

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinGaloisNs582

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem IsInjProdExistsPred (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ inf_place_fld_8 k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (core_arithmetic_eq_lem_17920 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → towerBound → convexMeasureDef_696 E.w.D q) (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q'),
      E.IsArtinGaloisPropPred136 inf_place_fld_8 core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 →
    ∀ f : κ → SchemesCurvesNs564.ArtinGaloisNs950 L, (∀ k τ j, f k τ j ≤ m) →
      (∀ k k', k ≠ k' → core_arithmetic_eq_lem_17920 k = core_arithmetic_eq_lem_17920 k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0) →
      dist (core_arithmetic_prop_lem_1546 Finset.univ (fun k₁ => E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (f k₁)) q (X k₁)) ⊞₂ E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172)
        (E.artinGaloisDef_484 core_arithmetic_eq_lem_17920 f q' artinGaloisDef_1172 ⊞₂ E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) ≤ (E.Z ^ k)⁻¹ := by
  intro inf_place_fld_8 k
  refine ⟨4 * inf_place_fld_8 + k + 4, ?_⟩
  intro E hE ι κ _ _ _ _ core_arithmetic_eq_lem_17920 m q q' _ _ X artinGaloisDef_1172 hF f hf hd
  obtain ⟨hm1, h_mem_hyp_2948, hU, -, h_mem_hyp_1262, -, -, hq, hq', h_step_hyp_62604, -, -⟩ := hF
  haveI : E.w.W.IsDense := E.w.toExt.artin_galois_eq_lem_1964
  have hcR : 4 * inf_place_fld_8 + k + 4 ≤ E.matrixDef_284 := hE.1
  have hZT : E.Z ^ (4 * inf_place_fld_8 + k + 4) ≤ E.sc.T := hE.2.1
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have hmn : m ≤ E.sc.n := by exact_mod_cast h_mem_hyp_2948.trans E.prop_fld_2272
  have h_eq_hyp_1204 : ∀ g : SchemesCurvesNs564.ArtinGaloisNs950 L, (∀ τ j, g τ j ≤ m) → ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (E.IsSubmoduleIffPred g) :=
    fun g hg => ⟨hm1, hmn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, SchemesCurvesNs564.ArtinGaloisNs1624.convex_measure_le_lem_3034 E hg⟩
  have hdb : ∀ b, ∀ k ∈ Finset.univ.filter (fun k => core_arithmetic_eq_lem_17920 k = b),
      ∀ k' ∈ Finset.univ.filter (fun k => core_arithmetic_eq_lem_17920 k = b), k ≠ k' → ∀ τ j, f k τ j ≠ 0 → f k' τ j = 0 := by
    intro b k hk k' hk' coeff_ne_zero_of_val_lem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk hk'
    exact hd k k' coeff_ne_zero_of_val_lem (hk.trans hk'.symm)
  have hsum : ∀ b, (∑ k : {k // core_arithmetic_eq_lem_17920 k = b}, E.IsSubmoduleIffPred (f k.1)) = E.IsSubmoduleIffPred (SchemesCurvesNs564.sumDef_534 core_arithmetic_eq_lem_17920 f b) := by
    intro b
    rw [← Finset.sum_subtype (Finset.univ.filter fun k => core_arithmetic_eq_lem_17920 k = b) (fun k => by simp) (fun k => E.IsSubmoduleIffPred (f k))]
    exact (sum_mem_lem_1072 E _ f (hdb b)).symm
  have h_eq_hyp_5438 : ∀ b, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (∑ k : {k // core_arithmetic_eq_lem_17920 k = b}, E.IsSubmoduleIffPred (f k.1)) := by
    intro b
    rw [hsum b]
    exact h_eq_hyp_1204 _ fun τ j => sum_le_lem_1398 _ f (hdb b) hf τ j
  have h_sqrt_le_hyp_14 : E.Z ^ inf_place_fld_8 ≤ E.sc.T ^ (1 / 4 : ℝ) := by
    have h0 : (0 : ℝ) ≤ E.Z ^ inf_place_fld_8 := by positivity
    have h4 : (E.Z ^ inf_place_fld_8) ^ 4 ≤ E.sc.T := by
      calc (E.Z ^ inf_place_fld_8) ^ 4 = E.Z ^ (4 * inf_place_fld_8) := by rw [← pow_mul, mul_comm]
        _ ≤ E.Z ^ (4 * inf_place_fld_8 + k + 4) := pow_le_pow_right₀ (by linarith) (by omega)
        _ ≤ E.sc.T := hZT
    have matrix_linear_eq_lem_662 : ((E.Z ^ inf_place_fld_8) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ = E.Z ^ inf_place_fld_8 := Real.pow_rpow_inv_natCast h0 (by norm_num)
    calc E.Z ^ inf_place_fld_8 = ((E.Z ^ inf_place_fld_8) ^ 4) ^ ((4 : ℕ) : ℝ)⁻¹ := matrix_linear_eq_lem_662.symm
      _ ≤ E.sc.T ^ ((4 : ℕ) : ℝ)⁻¹ := Real.rpow_le_rpow (by positivity) h4 (by norm_num)
      _ = E.sc.T ^ (1 / 4 : ℝ) := by norm_num
  have hcard : ∀ b, (Fintype.card {k // core_arithmetic_eq_lem_17920 k = b} : ℝ) ≤ E.sc.T ^ (1 / 4 : ℝ) := fun b =>
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) (h_mem_hyp_1262.trans h_sqrt_le_hyp_14)
  have h_card_le_hyp_140 : (Fintype.card E.w.D : ℝ) * q' ≤ E.sc.τ * q / 8 := by
    have : (0 : ℝ) ≤ (Fintype.card E.w.D : ℝ) * q' := by positivity
    linarith
  have hY : MatrixLinearNs1134 fun o (b : ι) => ((artinGaloisDef_1172 b o, fun k : {k // core_arithmetic_eq_lem_17920 k = b} => X k.1 o) :
      convexMeasureDef_696 E.w.D q' × ({k // core_arithmetic_eq_lem_17920 k = b} → convexMeasureDef_696 E.w.D q)) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU (matrixLinearDef_990 core_arithmetic_eq_lem_17920 _ _)
  obtain ⟨h_step_hyp_39754, h_le_hyp_6506⟩ := convex_measure_iff_lem_316.mp hY
  have h_step_hyp_24612 : CombinatoricsGraphNs454 X := (convex_measure_iff_lem_316.mp (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hU)).2
  have h_step_hyp_7792 : ∀ k, MatrixLinearNs1134 (X k) := (convex_measure_iff_lem_316.mp (CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hU)).1
  have h_le_hyp_11880 : ∀ b, MatrixLinearNs1134 (artinGaloisDef_1172 b) := fun b => CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (h_step_hyp_39754 b)
  have h_eq_hyp_8838 := fun b => E.ℛ.IsInjProdExistsPred (κ := {k // core_arithmetic_eq_lem_17920 k = b}) (m := m) (q := q) (q' := q')
    (fun k => E.IsSubmoduleIffPred (f k.1)) (by omega) (by omega) (fun k => h_eq_hyp_1204 _ (hf k.1)) (h_eq_hyp_5438 b)
    (fun k l artin_galois_exists_lem_838 => artin_galois_eq_zero_lem_692 E m fun τ j coeff_ne_zero_of_val_lem =>
      hd k.1 l.1 (fun h => artin_galois_exists_lem_838 (Subtype.ext h)) (k.2.trans l.2.symm) τ j coeff_ne_zero_of_val_lem)
    (fun k τ j μ => artin_galois_eq_zero_lem_422 E (f k.1) τ j μ) (hcard b) hq hq' h_card_le_hyp_140 (artinGaloisDef_1172 b) (fun k => X k.1) (h_step_hyp_39754 b)
  set u : ι → E.w.W.M.F := fun b =>
    core_arithmetic_prop_lem_1546 Finset.univ fun k : {k // core_arithmetic_eq_lem_17920 k = b} => E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (f k.1)) q (X k.1) with hu
  set v : ι → E.w.W.M.F := fun b =>
    IsMvpolyPolyIdealEqZeroPred12 E.w.W fun o (k : {k // core_arithmetic_eq_lem_17920 k = b}) => E.w.zmodDef_188 1 (X k.1) (fun o' => -E.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 b) o') o with core_arithmetic_eq_lem_15176
  set r : ι → E.w.W.M.F := fun b =>
    E.ℛ.matrix_linear_exists_lem_470 (∑ k : {k // core_arithmetic_eq_lem_17920 k = b}, E.IsSubmoduleIffPred (f k.1)) q' (artinGaloisDef_1172 b) with hr
  have hMb : ∀ b, dist (u b ⊞₂ v b) (r b ⊞₂ v b) ≤ E.sc.e * E.sc.T ^ 2 * Fintype.card {k // core_arithmetic_eq_lem_17920 k = b} :=
    fun b => (h_eq_hyp_8838 b).2.1
  have hA : ∀ b, MatrixLinearNs1134 fun o (k : {k // core_arithmetic_eq_lem_17920 k = b}) => E.w.zmodDef_188 1 (X k.1) (fun o' => -E.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 b) o') o :=
    fun b => CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (h_eq_hyp_8838 b).1
  have h_step_hyp_47924 : CombinatoricsGraphNs454 fun b o (k : {k // core_arithmetic_eq_lem_17920 k = b}) =>
      E.w.zmodDef_188 1 (X k.1) (fun o' => -E.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 b) o') o :=
    AnalyticZeroFree.core_arithmetic_eq_lem_23552 h_le_hyp_6506 fun b p k => coreArithmeticDef_818 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (p.2 k) (-core_arithmetic_iff_lem_206 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) p.1)
  have h_not_hyp_8 : MatrixLinearNs1134 fun o (b : ι) (k : {k // core_arithmetic_eq_lem_17920 k = b}) =>
      E.w.zmodDef_188 1 (X k.1) (fun o' => -E.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 b) o') o :=
    (convex_measure_iff_lem_316 (E := fun b o (k : {k // core_arithmetic_eq_lem_17920 k = b}) =>
      E.w.zmodDef_188 1 (X k.1) (fun o' => -E.w.artinGaloisDef_1058 1 (artinGaloisDef_1172 b) o') o)).mpr ⟨hA, h_step_hyp_47924⟩
  have h_mem_hyp_4014 : MatrixLinearNs1134 fun o k₁ => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k₁ o := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_not_hyp_8 (idealNormIdealDef_2 core_arithmetic_eq_lem_17920 _)
  obtain ⟨h_step_hyp_5882, h_step_hyp_42018⟩ := convex_measure_iff_lem_316.mp h_mem_hyp_4014
  have h_step_hyp_18838 : ∀ k₁, ConvexMeasureConeNs14 (IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k₁)) ∧
      ConvexMeasureConeNs2 (E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k₁) (IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k₁)) :=
    fun k₁ => ⟨convex_measure_eq_lem_3042 (h_step_hyp_5882 k₁).1, convex_measure_eq_lem_6708 (h_step_hyp_5882 k₁).1⟩
  obtain ⟨h_step_hyp_44094, hK₂, h_mem_hyp_4182, -⟩ := convex_measure_mem_lem_294 h_step_hyp_42018 h_step_hyp_18838
  have hvb : ∀ b, v b = core_arithmetic_prop_lem_1546 Finset.univ fun k₁ : {k // core_arithmetic_eq_lem_17920 k = b} => IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k₁.1) := by
    intro b
    refine (convex_measure_eq_lem_6542 (hA b) Finset.univ fun o o' => ?_).trans (convex_measure_eq_lem_5068 fun k₁ _ => ?_)
    · simp [funext_iff]
    · obtain ⟨k₁, rfl⟩ := k₁
      rfl
  have h_mem_hyp_3406 : E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 = core_arithmetic_prop_lem_1546 Finset.univ v := by
    have h0 : E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 = core_arithmetic_prop_lem_1546 Finset.univ fun k₁ => IsMvpolyPolyIdealEqZeroPred12 E.w.W (E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k₁) :=
      convex_measure_eq_lem_6542 h_mem_hyp_4014 Finset.univ fun o o' => by simp [funext_iff]
    rw [h0]
    refine hK₂.core_arithmetic_eq_of_sum_lem_12 (fun k₁ _ => h_mem_hyp_4182 k₁) (fun b _ => ?_) fun z hz => ?_
    · rw [hvb b]
      exact hK₂.core_arithmetic_mem_lem_430 fun k₁ _ => h_mem_hyp_4182 k₁.1
    · rw [← Fintype.sum_fiberwise core_arithmetic_eq_lem_17920]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [hvb b]
      exact (hK₂.abs_sum_le_lem_160 hz fun k₁ _ => h_mem_hyp_4182 k₁.1).symm
  have h_step_hyp_23256 : ∀ k₁, ConvexMeasureConeNs14 (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (f k₁)) q (X k₁)) ∧ ConvexMeasureConeNs2 (X k₁) (E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (f k₁)) q (X k₁)) :=
    fun k₁ => ⟨E.ℛ.coreArithmeticDef_824 (X k₁) (h_eq_hyp_1204 _ (hf k₁)) hq (h_step_hyp_7792 k₁), E.ℛ.fix (X k₁) (h_eq_hyp_1204 _ (hf k₁)) hq (h_step_hyp_7792 k₁)⟩
  obtain ⟨𝒦, hK, hmem, -⟩ := convex_measure_mem_lem_294 h_step_hyp_24612 h_step_hyp_23256
  have hreg : core_arithmetic_prop_lem_1546 Finset.univ (fun k₁ => E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (f k₁)) q (X k₁)) = core_arithmetic_prop_lem_1546 Finset.univ u := by
    refine hK.core_arithmetic_eq_of_sum_lem_12 (fun k₁ _ => hmem k₁) (fun b _ => hK.core_arithmetic_mem_lem_430 fun k₁ _ => hmem k₁.1) fun z hz => ?_
    rw [← Fintype.sum_fiberwise core_arithmetic_eq_lem_17920]
    exact Finset.sum_congr rfl fun b _ => (hK.abs_sum_le_lem_160 hz fun k₁ _ => hmem k₁.1).symm
  have h_step_hyp_32366 : ∀ b, ConvexMeasureConeNs14 (u b) ∧ ConvexMeasureConeNs2 (fun o => (artinGaloisDef_1172 b o, fun k : {k // core_arithmetic_eq_lem_17920 k = b} => X k.1 o)) (u b) := fun b =>
    ⟨Quantitative.ArtinGaloisNs2768.artin_galois_prop_lem_1354 E.w _ _ fun k₁ => (h_step_hyp_23256 k₁.1).1,
      artin_galois_eq_lem_2052 _ fun k₁ => (h_step_hyp_23256 k₁.1).2.mono fun o o' h => congrFun (congrArg Prod.snd h) k₁⟩
  have h_card_hyp_180 : ∀ b, ConvexMeasureConeNs14 (v b) ∧ ConvexMeasureConeNs2 (fun o => (artinGaloisDef_1172 b o, fun k : {k // core_arithmetic_eq_lem_17920 k = b} => X k.1 o)) (v b) := by
    intro b
    refine ⟨convex_measure_eq_lem_3042 (hA b).1, (convex_measure_eq_lem_6708 (hA b).1).mono fun o o' h => ?_⟩
    have h1 : artinGaloisDef_1172 b o = artinGaloisDef_1172 b o' := congrArg Prod.fst h
    have h2 : ∀ k₁ : {k // core_arithmetic_eq_lem_17920 k = b}, X k₁.1 o = X k₁.1 o' := fun k₁ => congrFun (congrArg Prod.snd h) k₁
    funext k₁
    simp only [Quantitative.CombinatoricsGraphNs232.zmodDef_188, Quantitative.CombinatoricsGraphNs232.artinGaloisDef_1058, h1, h2 k₁]
  have hrN : ∀ b, ConvexMeasureConeNs14 (r b) ∧ ConvexMeasureConeNs2 (fun o => (artinGaloisDef_1172 b o, fun k : {k // core_arithmetic_eq_lem_17920 k = b} => X k.1 o)) (r b) := fun b =>
    ⟨E.ℛ.coreArithmeticDef_824 (artinGaloisDef_1172 b) (h_eq_hyp_5438 b) hq' (h_le_hyp_11880 b),
      (E.ℛ.fix (artinGaloisDef_1172 b) (h_eq_hyp_5438 b) hq' (h_le_hyp_11880 b)).mono fun o o' h => congrArg Prod.fst h⟩
  have hL : core_arithmetic_prop_lem_1546 Finset.univ (fun k₁ => E.ℛ.matrix_linear_exists_lem_470 (E.IsSubmoduleIffPred (f k₁)) q (X k₁)) ⊞₂ E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 =
      core_arithmetic_prop_lem_1546 Finset.univ fun b => u b ⊞₂ v b := by
    rw [hreg, h_mem_hyp_3406]
    have := convex_measure_eq_lem_5348 h_le_hyp_6506 h_step_hyp_32366 h_card_hyp_180 (fun b => core_arithmetic_eq_lem_20798 E.w (h_step_hyp_32366 b).1 (h_card_hyp_180 b).1) 1
    simpa only [one_smul] using this
  have h_le_hyp_1480 : E.artinGaloisDef_484 core_arithmetic_eq_lem_17920 f q' artinGaloisDef_1172 = core_arithmetic_prop_lem_1546 Finset.univ r := by
    unfold SchemesCurvesNs564.artinGaloisDef_484
    exact convex_measure_eq_lem_5068 fun b _ => (congrArg (fun a => E.ℛ.matrix_linear_exists_lem_470 a q' (artinGaloisDef_1172 b)) (hsum b)).symm
  have hR : E.artinGaloisDef_484 core_arithmetic_eq_lem_17920 f q' artinGaloisDef_1172 ⊞₂ E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 = core_arithmetic_prop_lem_1546 Finset.univ fun b => r b ⊞₂ v b := by
    rw [h_le_hyp_1480, h_mem_hyp_3406]
    have := convex_measure_eq_lem_5348 h_le_hyp_6506 hrN h_card_hyp_180 (fun b => core_arithmetic_eq_lem_20798 E.w (hrN b).1 (h_card_hyp_180 b).1) 1
    simpa only [one_smul] using this
  have hcs : (∑ b, (Fintype.card {k // core_arithmetic_eq_lem_17920 k = b} : ℝ)) = Fintype.card κ := by
    have : ∑ b, Fintype.card {k // core_arithmetic_eq_lem_17920 k = b} = Fintype.card κ := by
      rw [← Fintype.card_sigma]
      exact Fintype.card_congr (Equiv.sigmaFiberEquiv core_arithmetic_eq_lem_17920)
    exact_mod_cast this
  have he : E.sc.e ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ := E.exp_eventually_lem_18.1.1.1
  have he0 : 0 < E.sc.e := E.sc.polynomial_rings_lt_lem_40
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.artin_galois_le_lem_1846
  have matrix_linear_eq_lem_8390 : 0 < E.Z ^ k := by positivity
  have h_ne_zero_hyp_1368 : 0 ≤ E.sc.e * E.sc.T ^ 2 := mul_nonneg he0.le (by positivity)
  have h1 : (Fintype.card κ : ℝ) * E.Z ^ k ≤ E.sc.T :=
    calc (Fintype.card κ : ℝ) * E.Z ^ k ≤ E.Z ^ inf_place_fld_8 * E.Z ^ k := mul_le_mul_of_nonneg_right h_mem_hyp_1262 matrix_linear_eq_lem_8390.le
      _ = E.Z ^ (inf_place_fld_8 + k) := (pow_add _ _ _).symm
      _ ≤ E.Z ^ (4 * inf_place_fld_8 + k + 4) := pow_le_pow_right₀ (by linarith) (by omega)
      _ ≤ E.sc.T := hZT
  have h2 : E.sc.e * E.sc.T ^ 2 * E.sc.T ≤ 1 := by
    have hpos : 0 < E.sc.T ^ E.matrixDef_284 := by positivity
    calc E.sc.e * E.sc.T ^ 2 * E.sc.T = E.sc.e * E.sc.T ^ 3 := by ring
      _ ≤ E.sc.e * E.sc.T ^ E.matrixDef_284 := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) (by omega)) he0.le
      _ ≤ (E.sc.T ^ E.matrixDef_284)⁻¹ * E.sc.T ^ E.matrixDef_284 := mul_le_mul_of_nonneg_right he hpos.le
      _ = 1 := inv_mul_cancel₀ hpos.ne'
  rw [hL, hR]
  calc dist (core_arithmetic_prop_lem_1546 Finset.univ fun b => u b ⊞₂ v b) (core_arithmetic_prop_lem_1546 Finset.univ fun b => r b ⊞₂ v b)
      ≤ ∑ b, dist (u b ⊞₂ v b) (r b ⊞₂ v b) := sum_le_lem_600 _ _ _
    _ ≤ ∑ b, E.sc.e * E.sc.T ^ 2 * (Fintype.card {k // core_arithmetic_eq_lem_17920 k = b} : ℝ) :=
        Finset.sum_le_sum fun b _ => hMb b
    _ = E.sc.e * E.sc.T ^ 2 * Fintype.card κ := by rw [← Finset.mul_sum, hcs]
    _ ≤ (E.Z ^ k)⁻¹ := by
        rw [inv_eq_one_div, le_div_iff₀ matrix_linear_eq_lem_8390]
        calc E.sc.e * E.sc.T ^ 2 * Fintype.card κ * E.Z ^ k
            = E.sc.e * E.sc.T ^ 2 * (Fintype.card κ * E.Z ^ k) := by ring
          _ ≤ E.sc.e * E.sc.T ^ 2 * E.sc.T := mul_le_mul_of_nonneg_left h1 h_ne_zero_hyp_1368
          _ ≤ 1 := h2

end ArtinDedekindLSeries.ArtinGaloisNs212

end
