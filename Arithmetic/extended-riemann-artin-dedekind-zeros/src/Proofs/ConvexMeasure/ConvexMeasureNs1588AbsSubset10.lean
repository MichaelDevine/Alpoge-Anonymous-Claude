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

namespace ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1588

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

theorem convex_measure_prop_lem_48 (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {J : Set ℝ} {y : W.M.F} (hy : AbsVariant4 (IsAbsZmodExistsPred2 S n Z J) y) :
    ConvexMeasureConeNs2 Z y := by
  induction hy with
  | pt hx =>
    obtain ⟨t, u, ht, -, rfl⟩ := hx
    exact abs_eq_lem_228 S ht IsConvexMeasureExistsPred82 u
  | box _ _ ih₁ ih₂ => exact convex_measure_mem_lem_420 ih₁ ih₂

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
    {Y : W.M.F} (hY : AbsVariant4 (IsAbsZmodExistsPred2 S n Z Iᶜ) Y) :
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
  have key : ∀ {y : W.M.F}, AbsVariant4 (IsAbsZmodExistsPred2 S n Z Iᶜ) y → ConvexMeasureConeNs2 Z y ∧
      tensorLiouvilleDef_126 (IsMvpolyPolyIdealEqZeroPred12 W Z) y ≤ tensorLiouvilleDef_126 (ideal_mem_of_mvpoly_poly_lem S n (fun _ : Fin (r + 1) => IsPrimeZmodLtPred4 n (Iᶜ.indicator fun _ => 1)) Z) y := by
    intro y hy
    induction hy with
    | pt hx =>
      obtain ⟨t, u, ht, h_mem_hyp_1378, rfl⟩ := hx
      refine ⟨abs_eq_lem_228 S ht IsConvexMeasureExistsPred82 u, le_of_eq ?_⟩
      rw [convex_measure_eq_lem_6250 S hW IsConvexMeasureExistsPred82, ← convex_measure_eq_lem_7518 S h_ideal_le_hyp_20 (fun _ => rfl) IsConvexMeasureExistsPred82 u,
        ← convex_measure_eq_lem_7518 S h_step_hyp_23234 (fun _ => rfl) IsConvexMeasureExistsPred82 u, convex_measure_eq_lem_1360 S h_ideal_le_hyp_20 ht IsConvexMeasureExistsPred82 u, convex_measure_eq_lem_1360 S h_step_hyp_23234 ht IsConvexMeasureExistsPred82 u]
      exact convex_measure_eq_lem_3888 h_mem_hyp_1378
    | box _ _ ih₁ ih₂ =>
      refine ⟨convex_measure_mem_lem_420 ih₁.1 ih₂.1, ?_⟩
      rw [convex_measure_eq_lem_2624 IsConvexMeasureExistsPred82 ih₁.1 ih₂.1]
      exact (add_le_add ih₁.2 ih₂.2).trans (convex_measure_le_lem_3684 _ _ _)
  exact convex_measure_le_lem_148 hF (key hY).2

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

end ArtinDedekindLSeries.ConvexMeasureNs1488.ConvexMeasureNs1588

namespace ArtinDedekindLSeries.ConvexMeasureNs1488

open AnalyticZeroFree AnalyticZeroFree.Cone PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ArtinGaloisNs38

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r n : ℕ}
  {Z : towerBound → Fin (r + 1) → ZMod (p ^ n)}

theorem convex_measure_le_of_measurable_lem_26 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {I : Set ℝ}
    (hI : MeasurableSet I) {t : AbsAbsStruct r} (ht : IsConvexMeasureEqPred56 n t) (h_mem_hyp_1378 : IsZmodEqZeroPred I t) (u : Node2) {Y : W.M.F}
    (hY : AbsVariant4 (IsAbsZmodExistsPred2 S n Z Iᶜ) Y) :
    tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S n t Z u) Y ≤ 0 := by
  choose B hB using fun i => (ht i).2.1
  set c : ℝ≥0 := ∑ i, B i with hc
  have hη := ConvexMeasureNs1588.convex_measure_eq_of_measurable_lem_112 (n := n) hI c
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
  have h_step_hyp_20210 := ConvexMeasureNs1588.convex_measure_prop_lem_48 S IsConvexMeasureExistsPred82 hY
  have h1 := ConvexMeasureNs1588.convex_measure_le_lem_3516 S IsConvexMeasureExistsPred82 ht hη hle u IsConvexMeasureExistsPred82.1 h_step_hyp_20210
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ideal_mem_of_mvpoly_poly_lem S n (fun _ : Fin (r + 1) => IsPrimeZmodLtPred4 n (I.indicator fun _ => c)) Z =
      c • ideal_mem_of_mvpoly_poly_lem S n (fun _ : Fin (r + 1) => IsPrimeZmodLtPred4 n (I.indicator fun _ => 1)) Z := by
    rw [← convex_measure_eq_of_zmod_lem_190 S (fun _ => ConvexMeasureNs1588.convex_measure_eq_of_measurable_lem_112 hI 1) c IsConvexMeasureExistsPred82]
    congr 1
    funext α m μ
    simp only [Pi.smul_apply, smul_eq_mul, IsPrimeZmodLtPred4]
    split_ifs
    · by_cases hμ : μ ∈ I <;> simp [Set.indicator_apply, hμ]
    · simp
  rw [polynomial_rings_eq_of_mvpoly_poly_lem_560, convex_measure_eq_lem_1146] at h1
  exact h1.trans (mul_nonpos_of_nonneg_of_nonpos c.coe_nonneg
    (ConvexMeasureNs1588.convex_measure_le_of_measurable_lem_30 S hW IsConvexMeasureExistsPred82 hI hY))

theorem sum_mem_of_measurable_disjoint_lem_2 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {κ : Type} (s : Finset κ)
    (I : κ → Set ℝ) (hI : ∀ k, MeasurableSet (I k)) (hdis : Set.PairwiseDisjoint (s : Set κ) I)
    (t : κ → AbsAbsStruct r) (ht : ∀ k, IsConvexMeasureEqPred56 n (t k)) (h_mem_hyp_1378 : ∀ k, IsZmodEqZeroPred (I k) (t k)) (u : κ → Node2) :
    norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 s fun k => IsAbsZmodPropPred8 S n (t k) Z (u k)) ^ 2 = ∑ k ∈ s, norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n (t k) Z (u k)) ^ 2 := by
  classical
  have h_step_hyp_38392 : ∀ (l : List κ) (J : Set ℝ), l ≠ [] → (∀ k ∈ l, IsZmodEqZeroPred J (t k)) →
      AbsVariant4 (IsAbsZmodExistsPred2 S n Z J) ((l.map fun k => IsAbsZmodPropPred8 S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) := by
    intro l J
    induction l with
    | nil => intro h; exact absurd rfl h
    | cons k l ih =>
      intro _ hl
      have hk : IsAbsZmodPropPred8 S n (t k) Z (u k) ∈ IsAbsZmodExistsPred2 S n Z J := ⟨t k, u k, ht k, hl k (by simp), rfl⟩
      by_cases coeff_ne_zero_of_val_lem : l = []
      · subst coeff_ne_zero_of_val_lem
        simpa using AbsVariant4.pt hk
      · exact AbsVariant4.box (AbsVariant4.pt hk) (ih coeff_ne_zero_of_val_lem fun j hj => hl j (by simp [hj]))
  have h_eq_hyp_1326 : ∀ l : List κ, l.Nodup → (∀ k ∈ l, k ∈ s) →
      norm_integral_eq_of_measurable_lem ((l.map fun k => IsAbsZmodPropPred8 S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) ^ 2 =
        (l.map fun k => norm_integral_eq_of_measurable_lem (IsAbsZmodPropPred8 S n (t k) Z (u k)) ^ 2).sum := by
    intro l
    induction l with
    | nil => intro _ _; simp [norm_integral_eq_of_measurable_lem]
    | cons k l ih =>
      intro hnd hs
      have h_step_hyp_410 := List.nodup_cons.1 hnd
      simp only [List.map_cons, List.foldr_cons, List.sum_cons]
      rw [convex_measure_le_lem_3988, ih h_step_hyp_410.2 fun j hj => hs j (by simp [hj])]
      have h0 : tensorLiouvilleDef_126 (IsAbsZmodPropPred8 S n (t k) Z (u k))
          ((l.map fun k => IsAbsZmodPropPred8 S n (t k) Z (u k)).foldr (· ⊞₂ ·) 0) = 0 := by
        by_cases coeff_ne_zero_of_val_lem : l = []
        · subst coeff_ne_zero_of_val_lem
          simp
        · have hon : ∀ j ∈ l, IsZmodEqZeroPred (I k)ᶜ (t j) := by
            intro j hj i m μ hμ
            have hjk : j ≠ k := fun h => h_step_hyp_410.1 (h ▸ hj)
            have hd : Disjoint (I j) (I k) :=
              hdis (Finset.mem_coe.2 (hs j (by simp [hj]))) (Finset.mem_coe.2 (hs k (by simp))) hjk
            exact h_mem_hyp_1378 j i m μ fun h_log_height_le_hyp_6 => Set.disjoint_left.1 hd h_log_height_le_hyp_6 (by simpa using hμ)
          have hw := h_step_hyp_38392 l (I k)ᶜ coeff_ne_zero_of_val_lem hon
          exact le_antisymm (convex_measure_le_of_measurable_lem_26 S hW hn IsConvexMeasureExistsPred82 (hI k) (ht k) (h_mem_hyp_1378 k) (u k) hw)
            (ConvexMeasureNs1588.convex_measure_le_lem_2712 S IsConvexMeasureExistsPred82 (ht k) (u k) (ConvexMeasureNs1588.convex_measure_prop_lem_48 S IsConvexMeasureExistsPred82 hw))
      rw [h0]
      ring
  rw [core_arithmetic_prop_lem_1546, h_eq_hyp_1326 s.toList (Finset.nodup_toList s) fun k hk => Finset.mem_toList.1 hk,
    Finset.sum_map_toList]

theorem convex_measure_eq_of_measurable_disjoint_lem_8 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {I J K : Set ℝ}
    (hI : MeasurableSet I) (matrix_eq_zero_lem_168 : MeasurableSet J) (hK : MeasurableSet K) (hIJ : Disjoint I J)
    (hIK : Disjoint I K) (hJK : Disjoint J K) {x y z : W.M.F} (hx : x ∈ IsAbsZmodExistsPred2 S n Z I)
    (hy : AbsVariant4 (IsAbsZmodExistsPred2 S n Z J) y) (hz : AbsVariant4 (IsAbsZmodExistsPred2 S n Z K) z) :
    (x ⊞₂ y) ⊞₂ z = x ⊞₂ (y ⊞₂ z) := by
  obtain ⟨t, u, ht, h_mem_hyp_1378, rfl⟩ := hx
  have hyI := ConvexMeasureNs1588.abs_subset_lem_10 (ConvexMeasureNs1588.convex_measure_mem_lem_226 S fun μ hμ => Set.disjoint_right.1 hIJ hμ) hy
  have hzI := ConvexMeasureNs1588.abs_subset_lem_10 (ConvexMeasureNs1588.convex_measure_mem_lem_226 S fun μ hμ => Set.disjoint_right.1 hIK hμ) hz
  refine ConvexMeasureNs1588.convex_measure_eq_lem_2954 ?_
  have h1 := convex_measure_le_of_measurable_lem_26 S hW hn IsConvexMeasureExistsPred82 hI ht h_mem_hyp_1378 u (AbsVariant4.box hyI hzI)
  have h2 := ConvexMeasureNs1588.convex_measure_le_lem_2712 S IsConvexMeasureExistsPred82 ht u (ConvexMeasureNs1588.convex_measure_prop_lem_48 S IsConvexMeasureExistsPred82 hy)
  have h3 := ConvexMeasureNs1588.convex_measure_le_lem_2712 S IsConvexMeasureExistsPred82 ht u (ConvexMeasureNs1588.convex_measure_prop_lem_48 S IsConvexMeasureExistsPred82 hz)
  linarith

theorem convex_measure_eq_of_measurable_disjoint_lem_6 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) (hn : 1 ≤ n) (IsConvexMeasureExistsPred82 : MatrixLinearNs1134 Z) {Δ : Type} {Z' : towerBound → Δ}
    (h_eq_hyp_5036 : Indep Z Z') {I J : Set ℝ} (hI : MeasurableSet I) (matrix_eq_zero_lem_168 : MeasurableSet J) (hIJ : Disjoint I J)
    {x y w : W.M.F} (hx : AbsVariant4 (IsAbsZmodExistsPred2 S n Z I) x) (hy : AbsVariant4 (IsAbsZmodExistsPred2 S n Z J) y) (hw : ConvexMeasureConeNs2 Z' w)
    (h_le_hyp_9900 : ConvexMeasureConeNs14 w) :
    (x ⊞₂ y) ⊞₂ w = x ⊞₂ (y ⊞₂ w) := by
  have e := (convex_measure_eq_lem_3186 h_eq_hyp_5036.symm h_le_hyp_9900 hw (ConvexMeasureNs1588.convex_measure_prop_lem_48 S IsConvexMeasureExistsPred82 hy) (ConvexMeasureNs1588.convex_measure_prop_lem_48 S IsConvexMeasureExistsPred82 hx)).2
  calc (x ⊞₂ y) ⊞₂ w = w ⊞₂ (y ⊞₂ x) := by rw [convex_measure_eq_lem_5090, convex_measure_eq_lem_5090 x y]
    _ = (w ⊞₂ y) ⊞₂ x := e
    _ = x ⊞₂ (y ⊞₂ w) := by rw [convex_measure_eq_lem_5090, convex_measure_eq_lem_5090 w y]

end ArtinDedekindLSeries.ConvexMeasureNs1488
