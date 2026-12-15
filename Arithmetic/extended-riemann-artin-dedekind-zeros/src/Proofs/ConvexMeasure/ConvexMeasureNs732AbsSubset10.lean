module
public import Proofs.ConvexMeasure.ConvexMeasureNs1488AbsVariant4
public import Proofs.ConvexMeasure.ConvexMeasureNs1588ConvexMeasureZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConeConvexMeasureEq
public import Proofs.ConvexMeasure.ConeConvexMeasureMemPart2
public import Proofs.ConvexMeasure.ConeConvexMeasureEqPart8
public import Proofs.ConvexMeasure.ConeMeasurableEq68
public import Proofs.ConvexMeasure.MatrixLinearNs370DisjointEq52
public import Proofs.ConvexMeasure.MatrixLinearNs370FramesSurjectivePart2
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleMetricConvexMeasureEqPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs732

open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ArtinDedekindLSeries.ConvexMeasureNs188

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

theorem abs_subset_lem_10 {G G' : Set W.M.F} (h : G ⊆ G') {y : W.M.F} (hy : AbsVariant4 G y) : AbsVariant4 G' y := by
  induction hy with
  | pt hx => exact AbsVariant4.pt (h hx)
  | box _ _ ih₁ ih₂ => exact AbsVariant4.box ih₁ ih₂

theorem convex_measure_mem_lem_226 {J J' : Set ℝ} (h : J ⊆ J') : IsAbsZmodExistsPred2 S n Z J ⊆ IsAbsZmodExistsPred2 S n Z J' := by
  rintro x ⟨t, u, ht, htJ, rfl⟩
  exact ⟨t, u, ht, fun i j μ hμ => htJ i j μ fun h_step_hyp_28012 => hμ (h h_step_hyp_28012), rfl⟩

theorem convex_measure_prop_lem_1200 {Γ : Type} {V : towerBound → Γ} {G : Set W.M.F} (hG : ∀ x ∈ G, ConvexMeasureConeNs2 V x) {y : W.M.F}
    (hy : AbsVariant4 G y) : ConvexMeasureConeNs2 V y := by
  induction hy with
  | pt hx => exact hG _ hx
  | box _ _ ih₁ ih₂ => exact convex_measure_mem_lem_420 ih₁ ih₂

theorem convex_measure_prop_lem_48 (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {J : Set ℝ} {y : W.M.F} (hy : AbsVariant4 (IsAbsZmodExistsPred2 S n Z J) y) :
    ConvexMeasureConeNs2 Z y :=
  convex_measure_prop_lem_1200 (G := IsAbsZmodExistsPred2 S n Z J) (fun _ ⟨_, u, ht, _, hx⟩ => hx ▸ abs_eq_lem_228 S ht IsConvexMeasureExistsPred82 u) hy

theorem convex_measure_prop_lem_148 (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {J : Set ℝ} {q : W.M.F} (hq : ConvexMeasureConeNs18 q) {y : W.M.F}
    (hy : AbsVariant4 (IsAbsZmodExistsPred2 S n Z J ∪ {q}) y) : ConvexMeasureConeNs2 Z y := by
  refine convex_measure_prop_lem_1200 (fun x hx => ?_) hy
  rcases hx with ⟨_, u, ht, _, hx⟩ | hx
  · exact hx ▸ abs_eq_lem_228 S ht IsConvexMeasureExistsPred82 u
  · rw [Set.mem_singleton_iff] at hx
    exact hx ▸ hq.polynomial_rings_exists_lem Z

theorem convex_measure_le_lem_2712 (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {t : AbsAbsStruct r} (ht : IsConvexMeasureEqPred56 n t) (u : Node2) {Y : W.M.F}
    (hY : ConvexMeasureConeNs2 Z Y) : 0 ≤ tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S n t Z u) Y :=
  convex_measure_le_lem_772 S ht IsConvexMeasureExistsPred82 u (hY.convex_measure_eq_lem_7594 IsConvexMeasureExistsPred82.1)

theorem convex_measure_eq_of_measurable_lem_112 {I : Set ℝ} (hI : MeasurableSet I) (c : ℝ≥0) :
    ConvexMeasureNs1910 n (IsPrimeZmodLtPred4 n (I.indicator fun _ => c)) :=
  convex_measure_prop_of_measurable_lem_60 (measurable_const.indicator hI)
    ⟨c, fun _ => Set.indicator_apply_le' (fun _ => le_rfl) (fun _ => by positivity)⟩ le_rfl

theorem convex_measure_eq_lem_6250 (hW : IsConvexMeasureIffPred8) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) :
    IsMvpolyPolyIdealEqZeroPred12 W Z = ideal_mem_of_mvpoly_poly_lem S n (fun _ => IsPrimeZmodLtPred4 n 1) Z := by
  haveI : NeZero (p ^ n) := ⟨pow_ne_zero _ (Fact.out : p.Prime).ne_zero⟩
  have hc : ∀ α, MatrixLinearNs1134 fun ω => Z ω α := fun α => ((convex_measure_iff_lem_316 (E := fun α ω => Z ω α)).1 IsConvexMeasureExistsPred82).1 α
  rw [convex_measure_eq_lem_6542 (e := fun α ω => Z ω α) IsConvexMeasureExistsPred82 Finset.univ fun ω ω' => by simp [funext_iff]]
  simp only [ideal_mem_of_mvpoly_poly_lem]
  refine convex_measure_eq_lem_5068 fun α _ => ?_
  rw [convex_measure_eq_lem_1766 S hW le_rfl (hc α)]
  congr 1
  funext ω
  exact (ZMod.natCast_zmod_val _).symm

theorem convex_measure_eq_lem_2904 (I : Set ℝ) :
    (fun _ : Fin (r + 1) => IsPrimeZmodLtPred4 n (1 : ℝ → ℝ≥0)) =
      (fun _ => IsPrimeZmodLtPred4 n (I.indicator fun _ => 1)) + fun _ => IsPrimeZmodLtPred4 n (Iᶜ.indicator fun _ => 1) := by
  funext α m μ
  simp only [Pi.add_apply, IsPrimeZmodLtPred4]
  split_ifs
  · by_cases hμ : μ ∈ I <;> simp [Set.indicator_apply, hμ]
  · simp

theorem convex_measure_eq_lem_3888 {I : Set ℝ} {t : AbsAbsStruct r} (ht : IsZmodEqZeroPred Iᶜ t) :
    primeSumPrimeDef p n (fun _ => IsPrimeZmodLtPred4 n 1) t = primeSumPrimeDef p n (fun _ => IsPrimeZmodLtPred4 n (Iᶜ.indicator fun _ => 1)) t := by
  unfold primeSumPrimeDef matrixMatrixDef_4
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun m hm => ?_
  have hm' : m < n := Finset.mem_range.1 hm
  unfold primeIntegralPrimeDef
  congr 1
  funext μ
  simp only [IsPrimeZmodLtPred4, if_pos hm', AnalyticZeroFree.core_arithmetic_prop_lem_2, Set.indicator_apply]
  by_cases hμ : μ ∈ I
  · have h0 : t i m μ = 0 := ht i m μ (by simpa using hμ)
    simp [h0]
  · simp only [Set.indicator]
    split_ifs <;> simp_all

theorem convex_measure_le_lem_148 {F a b Y : W.M.F} (hF : F = a ⊞₂ b) (h : tensorLiouvilleDef_126 F Y ≤ tensorLiouvilleDef_126 b Y) : tensorLiouvilleDef_126 a Y ≤ 0 := by
  have h2 := convex_measure_le_lem_3684 Y a b
  rw [← hF, convex_measure_eq_lem_500 Y a, convex_measure_eq_lem_500 Y b, convex_measure_eq_lem_500 Y F] at h2
  linarith

theorem convex_measure_le_of_measurable_lem_30 (hW : IsConvexMeasureIffPred8) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {I : Set ℝ} (hI : MeasurableSet I)
    {q : W.M.F} (hq : ConvexMeasureConeNs18 q) {Y : W.M.F} (hY : AbsVariant4 (IsAbsZmodExistsPred2 S n Z Iᶜ ∪ {q}) Y) :
    tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n (fun _ : Fin (r + 1) => IsPrimeZmodLtPred4 n (I.indicator fun _ => 1)) Z) Y ≤ 0 := by
  have h_eq_hyp_5670 := convex_measure_eq_of_measurable_lem_112 (n := n) hI 1
  have h_mem_hyp_2310 := convex_measure_eq_of_measurable_lem_112 (n := n) hI.compl 1
  have h1 : ConvexMeasureNs1910 n (IsPrimeZmodLtPred4 n (1 : ℝ → ℝ≥0)) :=
    convex_measure_prop_of_measurable_lem_60 measurable_const ⟨1, fun _ => le_rfl⟩ le_rfl
  have h_ideal_le_hyp_20 : IsConvexMeasureEqPred56 n (fun _ : Fin (r + 1) => IsPrimeZmodLtPred4 n (1 : ℝ → ℝ≥0)) := fun _ => h1
  have h_step_hyp_23234 : IsConvexMeasureEqPred56 n (fun _ : Fin (r + 1) => IsPrimeZmodLtPred4 n (Iᶜ.indicator fun _ => (1 : ℝ≥0))) := fun _ => h_mem_hyp_2310
  have hF : IsMvpolyPolyIdealEqZeroPred12 W Z = ideal_mem_of_mvpoly_poly_lem S n (fun _ : Fin (r + 1) => IsPrimeZmodLtPred4 n (I.indicator fun _ => 1)) Z ⊞₂
      ideal_mem_of_mvpoly_poly_lem S n (fun _ : Fin (r + 1) => IsPrimeZmodLtPred4 n (Iᶜ.indicator fun _ => 1)) Z := by
    rw [convex_measure_eq_lem_6250 S hW IsConvexMeasureExistsPred82, convex_measure_eq_lem_2904 I]
    exact convex_measure_eq_lem_3290 S (fun _ => h_eq_hyp_5670) (fun _ => h_mem_hyp_2310) IsConvexMeasureExistsPred82
  have key : ∀ {y : W.M.F}, AbsVariant4 (IsAbsZmodExistsPred2 S n Z Iᶜ ∪ {q}) y → ConvexMeasureConeNs2 Z y ∧
      tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Z) y ≤ tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n (fun _ : Fin (r + 1) => IsPrimeZmodLtPred4 n (Iᶜ.indicator fun _ => 1)) Z) y := by
    intro y hy
    induction hy with
    | pt hx =>
      rcases hx with ⟨t, u, ht, h_mem_hyp_1378, rfl⟩ | hx
      · refine ⟨abs_eq_lem_228 S ht IsConvexMeasureExistsPred82 u, le_of_eq ?_⟩
        rw [convex_measure_eq_lem_6250 S hW IsConvexMeasureExistsPred82, ← convex_measure_eq_lem_7518 S h_ideal_le_hyp_20 (fun _ => rfl) IsConvexMeasureExistsPred82 u,
          ← convex_measure_eq_lem_7518 S h_step_hyp_23234 (fun _ => rfl) IsConvexMeasureExistsPred82 u, convex_measure_eq_lem_1360 S h_ideal_le_hyp_20 ht IsConvexMeasureExistsPred82 u, convex_measure_eq_lem_1360 S h_step_hyp_23234 ht IsConvexMeasureExistsPred82 u]
        exact convex_measure_eq_lem_3888 h_mem_hyp_1378
      · rw [Set.mem_singleton_iff] at hx
        rw [hx]
        refine ⟨hq.polynomial_rings_exists_lem Z, ?_⟩
        have hN : tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Z) q ≤ 0 := by
          rw [convex_measure_eq_lem_6250 S hW IsConvexMeasureExistsPred82, ← convex_measure_eq_lem_7518 S h_ideal_le_hyp_20 (fun _ => rfl) IsConvexMeasureExistsPred82 none]
          exact abs_eq_lem_548 S h_ideal_le_hyp_20 IsConvexMeasureExistsPred82 none q hq
        have hP : 0 ≤ tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n (fun _ : Fin (r + 1) => IsPrimeZmodLtPred4 n (Iᶜ.indicator fun _ => 1)) Z) q := by
          rw [← convex_measure_eq_lem_7518 S h_step_hyp_23234 (fun _ => rfl) IsConvexMeasureExistsPred82 none]
          exact convex_measure_le_lem_2712 S IsConvexMeasureExistsPred82 h_step_hyp_23234 none (hq.polynomial_rings_exists_lem Z)
        linarith
    | box _ _ ih₁ ih₂ =>
      refine ⟨convex_measure_mem_lem_420 ih₁.1 ih₂.1, ?_⟩
      rw [convex_measure_eq_lem_2624 IsConvexMeasureExistsPred82 ih₁.1 ih₂.1]
      exact (add_le_add ih₁.2 ih₂.2).trans (convex_measure_le_lem_3684 _ _ _)
  exact convex_measure_le_lem_148 hF (key hY).2

theorem convex_measure_le_of_measurable_lem_42 (hW : IsConvexMeasureIffPred8) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {I : Set ℝ} (hI : MeasurableSet I)
    {t : AbsAbsStruct r} (ht : IsConvexMeasureEqPred56 n t) (h_mem_hyp_1378 : IsZmodEqZeroPred I t) (u : Node2) {q : W.M.F} (hq : ConvexMeasureConeNs18 q) {Y : W.M.F}
    (hY : AbsVariant4 (IsAbsZmodExistsPred2 S n Z Iᶜ ∪ {q}) Y) :
    tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S n t Z u) Y ≤ 0 := by
  choose B hB using fun i => (ht i).2.1
  set c : ℝ≥0 := ∑ i, B i with hc
  have hη := convex_measure_eq_of_measurable_lem_112 (n := n) hI c
  have hle : ∀ i m μ, t i m μ ≤ IsPrimeZmodLtPred4 n (I.indicator fun _ => c) m μ := by
    intro i m μ
    simp only [IsPrimeZmodLtPred4]
    split_ifs with hm
    · by_cases hμ : μ ∈ I
      · rw [Set.indicator_of_mem hμ]
        exact (hB i m μ).trans (Finset.single_le_sum (fun j _ => by positivity) (Finset.mem_univ i))
      · rw [h_mem_hyp_1378 i m μ hμ]
        positivity
    · simp [(ht i).2.2.2 m (not_lt.1 hm)]
  have h_step_hyp_20210 := convex_measure_prop_lem_148 S IsConvexMeasureExistsPred82 hq hY
  have h1 := ConvexMeasureNs1588.convex_measure_le_lem_3516 S IsConvexMeasureExistsPred82 ht hη hle u IsConvexMeasureExistsPred82.1 h_step_hyp_20210
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ideal_mem_of_mvpoly_poly_lem S n (fun _ : Fin (r + 1) => IsPrimeZmodLtPred4 n (I.indicator fun _ => c)) Z =
      c • ideal_mem_of_mvpoly_poly_lem S n (fun _ : Fin (r + 1) => IsPrimeZmodLtPred4 n (I.indicator fun _ => 1)) Z := by
    rw [← convex_measure_eq_of_zmod_lem_190 S (fun _ => convex_measure_eq_of_measurable_lem_112 hI 1) c IsConvexMeasureExistsPred82]
    congr 1
    funext α m μ
    simp only [Pi.smul_apply, smul_eq_mul, IsPrimeZmodLtPred4]
    split_ifs
    · by_cases hμ : μ ∈ I <;> simp [Set.indicator_apply, hμ]
    · simp
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, convex_measure_eq_lem_1146] at h1
  exact h1.trans (mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg
    (convex_measure_le_of_measurable_lem_30 S hW IsConvexMeasureExistsPred82 hI hq hY))

theorem convex_measure_eq_lem_2954 {x y z : W.M.F} (h : tensorLiouvilleDef_126 x (y ⊞₂ z) ≤ tensorLiouvilleDef_126 x y + tensorLiouvilleDef_126 x z) :
    (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  have hu : norm_integral_eq_of_measurable_lem ((x ⊞₂ y) ⊞₂ z) ^ 2 =
      norm_integral_eq_of_measurable_lem x ^ 2 + norm_integral_eq_of_measurable_lem y ^ 2 + 2 * tensorLiouvilleDef_126 x y + norm_integral_eq_of_measurable_lem z ^ 2 + 2 * tensorLiouvilleDef_126 (x ⊞₂ y) z := by
    rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988]
  have core_arithmetic_eq_lem_15176 : norm_integral_eq_of_measurable_lem (x ⊞₂ (y ⊞₂ z)) ^ 2 =
      norm_integral_eq_of_measurable_lem x ^ 2 + (norm_integral_eq_of_measurable_lem y ^ 2 + norm_integral_eq_of_measurable_lem z ^ 2 + 2 * tensorLiouvilleDef_126 y z) + 2 * tensorLiouvilleDef_126 x (y ⊞₂ z) := by
    rw [convex_measure_le_lem_3988, convex_measure_le_lem_3988]
  have ideal_mem_lem_130 : ∀ a : W.M.F, tensorLiouvilleDef_126 a a = norm_integral_eq_of_measurable_lem a ^ 2 := fun a => by simp only [CoreArithmeticNs3666.tensorLiouvilleDef_126, dist_self]; ring
  have h1 := convex_measure_le_lem_3684 ((x ⊞₂ y) ⊞₂ z) x (y ⊞₂ z)
  have h2 := convex_measure_le_lem_3684 ((x ⊞₂ y) ⊞₂ z) y z
  have h3 := convex_measure_le_lem_3684 x (x ⊞₂ y) z
  have h_eq_hyp_9622 := convex_measure_le_lem_3684 x x y
  have h4 := convex_measure_le_lem_3684 y (x ⊞₂ y) z
  have h_eq_hyp_1048 := convex_measure_le_lem_3684 y y x
  have h5 := convex_measure_le_lem_3684 z (x ⊞₂ y) z
  rw [convex_measure_eq_lem_5090 y x] at h_eq_hyp_1048
  have hd : dist ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 = norm_integral_eq_of_measurable_lem ((x ⊞₂ y) ⊞₂ z) ^ 2 +
      norm_integral_eq_of_measurable_lem (x ⊞₂ (y ⊞₂ z)) ^ 2 - 2 * tensorLiouvilleDef_126 ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) := by
    simp only [CoreArithmeticNs3666.tensorLiouvilleDef_126]; ring
  have hc1 := convex_measure_eq_lem_500 ((x ⊞₂ y) ⊞₂ z) x
  have norm_le_lem_26 := convex_measure_eq_lem_500 ((x ⊞₂ y) ⊞₂ z) y
  have hc3 := convex_measure_eq_lem_500 ((x ⊞₂ y) ⊞₂ z) z
  have h_eq_hyp_1426 := convex_measure_eq_lem_500 y x
  have h_eq_hyp_3754 := convex_measure_eq_lem_500 (x ⊞₂ y) z
  have hxx := ideal_mem_lem_130 x
  have h_step_hyp_19990 := ideal_mem_lem_130 y
  have h_eq_hyp_7932 := ideal_mem_lem_130 z
  have hle : dist ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 ≤ 0 := by linarith
  have h0 : dist ((x ⊞₂ y) ⊞₂ z) (x ⊞₂ (y ⊞₂ z)) ^ 2 = 0 := le_antisymm hle (sq_nonneg _)
  exact dist_eq_zero.1 ((pow_eq_zero_iff two_ne_zero).1 h0)

theorem convex_measure_prop_of_measurable_lem_20 (hW : IsConvexMeasureIffPred8) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {I : Set ℝ} (hI : MeasurableSet I) {x y : W.M.F}
    (hx : x ∈ IsAbsZmodExistsPred2 S n Z I) (hy : y = 0 ∨ AbsVariant4 (IsAbsZmodExistsPred2 S n Z Iᶜ) y) (h_le_hyp_5110 : ConvexMeasureConeNs14 y) :
    ConvexMeasureConeNs14 (x ⊞₂ y) := by
  obtain ⟨t, u, ht, h_mem_hyp_1378, rfl⟩ := hx
  intro q hq
  have hw : AbsVariant4 (IsAbsZmodExistsPred2 S n Z Iᶜ ∪ {q}) (y ⊞₂ q) := by
    rcases hy with rfl | hy
    · rw [convex_measure_eq_lem_2438]
      exact AbsVariant4.pt (Set.mem_union_right _ (Set.mem_singleton q))
    · exact AbsVariant4.box (abs_subset_lem_10 Set.subset_union_left hy)
        (AbsVariant4.pt (Set.mem_union_right _ (Set.mem_singleton q)))
  have h1 := convex_measure_le_of_measurable_lem_42 S hW IsConvexMeasureExistsPred82 hI ht h_mem_hyp_1378 u hq hw
  have hxq := convex_measure_le_lem_2712 S IsConvexMeasureExistsPred82 ht u (hq.polynomial_rings_exists_lem Z)
  have hxy : 0 ≤ tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S n t Z u) y := by
    rcases hy with rfl | hy
    · simp
    · exact convex_measure_le_lem_2712 S IsConvexMeasureExistsPred82 ht u (convex_measure_prop_lem_48 S IsConvexMeasureExistsPred82 hy)
  have polynomial_rings_eq_lem_3176 := h_le_hyp_5110 q hq
  have h_eq_hyp_7968 := convex_measure_eq_lem_2954 (x := IsAbsZmodPropPred8 S n t Z u) (y := y) (z := q) (by linarith)
  have e1 := convex_measure_le_lem_3988 (IsAbsZmodPropPred8 S n t Z u ⊞₂ y) q
  have e2 := convex_measure_le_lem_3988 (IsAbsZmodPropPred8 S n t Z u) (y ⊞₂ q)
  have matrix_linear_eq_lem_9940 := convex_measure_le_lem_3988 (IsAbsZmodPropPred8 S n t Z u) y
  have matrix_linear_eq_lem_662 := convex_measure_le_lem_3988 y q
  rw [h_eq_hyp_7968] at e1
  linarith

theorem measurable_eq_lem_12 (a : ℝ) : MeasurableSet (IsAbsLePred30 a) := measurableSet_Ici

theorem measurable_eq_lem_116 (a : ℝ) {B : Set ℝ} (hB : MeasurableSet B) (e : ℕ) :
    MeasurableSet (IsPrimePrimeLtPred6 a B e) :=
  (hB.diff (measurable_eq_lem_12 a)).inter
    (measurableSet_lt (by fun_prop : Continuous fun μ : ℝ => |a - e * μ|).measurable
      (by fun_prop : Continuous fun μ : ℝ => μ / 3).measurable)

theorem measurable_prop_lem_10 (a lo : ℝ) {B : Set ℝ} (hB : MeasurableSet B) :
    MeasurableSet (convexMeasureDef_88 a lo B) :=
  ((measurable_eq_lem_12 a).union
    (Finset.measurableSet_biUnion _ fun e _ => measurable_eq_lem_116 a hB e)).compl

theorem disjoint_prop_lem_10 (a : ℝ) (B : Set ℝ) {e e' : ℕ} (h : e ≠ e') :
    Disjoint (IsPrimePrimeLtPred6 a B e) (IsPrimePrimeLtPred6 a B e') := by
  rw [Set.disjoint_left]
  rintro μ ⟨-, h1⟩ ⟨-, h2⟩
  simp only [Set.mem_setOf_eq] at h1 h2
  obtain ⟨h_step_hyp_62540, h1b⟩ := abs_lt.1 h1
  obtain ⟨h_step_hyp_34306, h2b⟩ := abs_lt.1 h2
  have hμ : 0 < μ := by linarith
  rcases lt_or_gt_of_ne h with h' | h'
  · have h'' : (e : ℝ) + 1 ≤ e' := by exact_mod_cast h'
    nlinarith [mul_le_mul_of_nonneg_right h'' hμ.le]
  · have h'' : (e' : ℝ) + 1 ≤ e := by exact_mod_cast h'
    nlinarith [mul_le_mul_of_nonneg_right h'' hμ.le]

theorem convex_measure_eq_lem_4952 {I I' : Set ℝ} (h : I ⊆ I') {t : AbsAbsStruct r} (ht : IsZmodEqZeroPred I t) : IsZmodEqZeroPred I' t :=
  fun i j μ hμ => ht i j μ fun h_step_hyp_37714 => hμ (h h_step_hyp_37714)

theorem convex_measure_eq_lem_3556 (a : ℝ) (b c : ℕ → ℝ → ℝ≥0) : IsZmodEqZeroPred (IsAbsLePred30 a) (convexMeasureDef_196 r a b c) := by
  intro i j μ hμ
  simp [convexMeasureDef_196, Set.indicator, hμ]

theorem convex_measure_prop_lem_502 (a : ℝ) (c : ℕ → ℝ → ℝ≥0) (PolynomialRingsNs1632 : ℕ) (B : Set ℝ) (e : ℕ) :
    IsZmodEqZeroPred (IsPrimePrimeLtPred6 a B e) (IsConvexMeasureLtPred14 r a c PolynomialRingsNs1632 B e) := by
  intro i j μ hμ
  simp [IsConvexMeasureLtPred14, Set.indicator, hμ]

theorem convex_measure_eq_zero_lem_1054 (a lo : ℝ) (b c : ℕ → ℝ → ℝ≥0) (B : Set ℝ) : IsZmodEqZeroPred (convexMeasureDef_88 a lo B) (convexMeasureDef_502 r a lo b c B) := by
  intro i j μ hμ
  simp [convexMeasureDef_502, Set.indicator, hμ]

theorem convex_measure_eq_zero_lem_668 {ι : Type} (t : ι → AbsAbsStruct r) (ht : ∀ k, IsConvexMeasureEqPred56 n (t k)) (u : ι → Node2) (J : Set ℝ)
    (l : List ι) (hl : ∀ k ∈ l, IsZmodEqZeroPred J (t k)) :
    (l.map fun k => IsAbsZmodPropPred8 S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0 = 0 ∨
      AbsVariant4 (IsAbsZmodExistsPred2 S n Z J) ((l.map fun k => IsAbsZmodPropPred8 S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := by
  induction l with
  | nil => exact Or.inl rfl
  | cons k l ih =>
    have hk : IsAbsZmodPropPred8 S n (t k) Z (u k) ∈ IsAbsZmodExistsPred2 S n Z J := ⟨t k, u k, ht k, hl k (by simp), rfl⟩
    right
    simp only [List.map_cons, List.foldr_cons]
    rcases ih fun j hj => hl j (by simp [hj]) with h | h
    · rw [h, convex_measure_eq_lem_2852]
      exact AbsVariant4.pt hk
    · exact AbsVariant4.box (AbsVariant4.pt hk) h

end ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs732
