module
public import Proofs.ConvexMeasure.ConvexMeasureNs264PrimeZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs188Zmod382

public import Proofs.ConvexMeasure.ConvexMeasureNs264PrimeZmod
public import Proofs.ConvexMeasure.ConvexMeasureNs188Zmod382
public import Proofs.ConvexMeasure.ConvexMeasureNs264ConvexMeasure996
public import Proofs.ConvexMeasure.ConvexMeasureNs188ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasureEq
public import Proofs.ConvexMeasure.ConvexMeasureNs560ConvexMeasure1488
public import Proofs.MatrixLinear.MatrixLinearNs576ZmodEqLin
public import Proofs.CombinatoricsGraph.MatrixLinearNs370CombinatoricsGraphMem
public import Proofs.ConvexMeasure.ConvexMeasureNs450ZmodMem34
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.MatrixLinear.ConvexMeasureNs1600StateMatrixLinear1454Part2
public import Proofs.ConvexMeasure.CombinatoricsGraphNs794OneConvexMeasure904Part2
public import Proofs.CoreArithmetic.CoreArithmeticNs74CoreArithmeticZmodPart2
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConeAbelianHeightsMem
public import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart38
public import Proofs.ConvexMeasure.ConeMeasurableEq68
public import Proofs.ConvexMeasure.ArtinGaloisNs1612ConvexMeasureEqPart2
public import Proofs.MatrixLinear.MatrixLinearNs1650AbsPart2

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArtinDedekindLSeries.ConvexMeasureNs1080
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs1650 CoreArithmeticNs3666 CoreArithmeticNs176 ConvexMeasureNs2026 ArtinDedekindLSeries.ConvexMeasureNs188 ArtinDedekindLSeries.ConvexMeasureNs188.ConvexMeasureNs264

variable {p : ℕ} [Fact p.Prime] {W : primeZmodDef_40 p} [W.IsDense] {D : ConvexMeasureNs90 W} (S : WittSubspaceNs1120 D) {r : ℕ}


theorem convex_measure_prop_lem_186 {a : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 1 a) (ι : ℕ ↪ ℕ) (w : Node2) :
    (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1))).ArtinGaloisNs2186 (IsAbsZmodPropPred8 S 1 a (zmodDef_382 ι r) w) := by
  have hfix := abs_eq_lem_228 S ha (ConvexMeasureNs560.convex_measure_eq_lem_6850 (p := p) (ι := ι) (r := r)) w
  have h_lin_indep_not_hyp : DependsOn (zmodDef_382 (p := p) ι r) ((IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1) : Finset CombinatoricsGraphNs16) : Set CombinatoricsGraphNs16) := by
    intro x y h
    funext l
    exact prime_eq_zero_lem_4 (m := 0) (l := (l : ℕ)) (I := IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1))
      (Finset.mem_image_of_mem _ (Finset.mem_range.2 l.2)) h
  exact ConvexMeasureNs878.convex_measure_iff_lem_40.2 (hfix.convex_measure_prop_lem_1182 h_lin_indep_not_hyp)

theorem IsMvpolyPolyEqPred34 {a b : AbsAbsStruct r} (ha : IsConvexMeasureEqPred56 1 a) (hb : IsConvexMeasureEqPred56 1 b) (ι : ℕ ↪ ℕ) (w : Node2) {y : W.M.F}
    (hy : (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1))).MatrixLinearNs2764 W y) :
    IsAbsZmodPropPred8 S 1 (a + b) (zmodDef_382 ι r) w ⊞₂ y = IsAbsZmodPropPred8 S 1 a (zmodDef_382 ι r) w ⊞₂ (IsAbsZmodPropPred8 S 1 b (zmodDef_382 ι r) w ⊞₂ y) := by
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (zmodDef_382 (p := p) ι r) := ConvexMeasureNs560.convex_measure_eq_lem_6850 (p := p) (ι := ι) (r := r)
  have polynomial_rings_eq_of_mvpoly_poly_lem_560 : ∀ (c : ℝ≥0) (t : AbsAbsStruct r), IsConvexMeasureEqPred56 1 t → IsConvexMeasureEqPred56 1 (c • t) := by
    intro c t ht i
    obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ht i
    refine ⟨fun m => (h1 m).const_smul c, ⟨c * B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (hB m μ) zero_le
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (h3 m μ) zero_le
    · simp only [Pi.smul_apply, h4 m hm, _root_.smul_zero]
  let K : Set W.M.F := {z | ∃ c : AbsAbsStruct r, IsConvexMeasureEqPred56 1 c ∧ z = IsAbsZmodPropPred8 S 1 c (zmodDef_382 ι r) w}
  have hK : ConvexMeasureConeNs22 K := by
    refine ⟨⟨0 • a, polynomial_rings_eq_of_mvpoly_poly_lem_560 0 a ha, ?_⟩, ?_, ?_⟩
    · rw [convex_measure_eq_lem_6202 S ha 0 IsConvexMeasureExistsPred82 w, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]
    · rintro c z ⟨t, ht, rfl⟩
      exact ⟨c • t, polynomial_rings_eq_of_mvpoly_poly_lem_560 c t ht, (convex_measure_eq_lem_6202 S ht c IsConvexMeasureExistsPred82 w).symm⟩
    · rintro z ⟨t, ht, rfl⟩ z' ⟨t', ht', rfl⟩
      have h_ne_hyp_304 : IsConvexMeasureEqPred56 1 (t + t') := by
        intro i
        obtain ⟨h1, ⟨B, hB⟩, h3, h4⟩ := ht i
        obtain ⟨h_eq_hyp_8490, ⟨B', hB'⟩, h_eq_hyp_9622, h_eq_hyp_1048⟩ := ht' i
        refine ⟨fun m => (h1 m).add (h_eq_hyp_8490 m), ⟨B + B', fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
        · simp only [Pi.add_apply]
          exact add_le_add (hB m μ) (hB' m μ)
        · simp only [Pi.add_apply]
          exact add_le_add (h3 m μ) (h_eq_hyp_9622 m μ)
        · simp only [Pi.add_apply, h4 m hm, h_eq_hyp_1048 m hm, add_zero]
      exact ⟨t + t', h_ne_hyp_304, (convex_measure_eq_lem_5826 S ht ht' IsConvexMeasureExistsPred82 w).symm⟩
  have hN : ∀ x ∈ K, ConvexMeasureConeNs14 x ∧ (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1))).ArtinGaloisNs2186 x := by
    rintro x ⟨t, ht, rfl⟩
    exact ⟨abs_eq_lem_548 S ht IsConvexMeasureExistsPred82 w, convex_measure_prop_lem_186 S ht ι w⟩
  have h0 : (WittSubspaceNs122.core_arithmetic_le_lem_6 (IsZmodLePred12 (p ^ (0 + 1)) ι (r + 1))).MatrixLinearNs2764 W (0 : W.M.F) := (WittSubspaceNs122.closed_abs_eq_lem_18 _).1.zero
  have h := (convex_measure_eq_lem_2246 hK hN ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ h0 hy).2.2
  rw [convex_measure_eq_lem_2852, convex_measure_eq_lem_2438] at h
  rw [convex_measure_eq_lem_5826 S ha hb IsConvexMeasureExistsPred82 w, h]

theorem convex_measure_eq_lem_4856 (f f' g g' : ℝ → ℝ≥0) :
    primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (f + f')) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (g + g')) =
      primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 f) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 g) + primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 f') (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 g') := by
  funext i j μ
  simp only [primeZmodDef, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, Pi.add_apply]
  split_ifs <;> simp [smul_add, Pi.add_apply] <;> ring

theorem convex_measure_prop_of_measurable_lem_58 {f g : ℝ → ℝ≥0} (hf : Measurable f) (hg : Measurable g) (hfb : ∃ B : ℝ≥0, ∀ μ, f μ ≤ B)
    (hgb : ∃ B : ℝ≥0, ∀ μ, g μ ≤ B) : IsConvexMeasureEqPred56 1 (primeZmodDef r (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 f) (AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 g)) := by
  obtain ⟨ArtinGaloisNs1484, hBf⟩ := hfb
  obtain ⟨CoreArithmeticNs1276, hBg⟩ := hgb
  intro i
  refine ⟨fun m => ?_, ⟨(r : ℝ≥0) * ArtinGaloisNs1484 + CoreArithmeticNs1276, fun m μ => ?_⟩, fun m μ => ?_, fun m hm => ?_⟩
  · simp only [primeZmodDef, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4]
    split_ifs
    · exact (hf.const_smul _).add hg
    · exact ((measurable_const).const_smul _).add measurable_const
  · simp only [primeZmodDef, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4]
    split_ifs
    · rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
      refine add_le_add (mul_le_mul (by exact_mod_cast Nat.sub_le r i) (hBf μ) zero_le zero_le) (hBg μ)
    · simp
  · have hm' : ¬ m + 1 < 1 := by omega
    simp [primeZmodDef, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, hm']
  · have hm' : ¬ m < 1 := by omega
    simp [primeZmodDef, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, hm']

omit [Fact p.Prime] in
theorem measurable_prime_sum_exists_lem (ω c : ℕ → ℝ → ℝ≥0) : ConvexMeasureNs1216 p (primeZmodDef r ω c) := by
  intro i j μ _
  simp only [primeZmodDef, Pi.add_apply, Pi.smul_apply]
  refine add_le_add (nsmul_le_nsmul_left zero_le ?_) le_rfl
  simp only [Fin.val_succ, Fin.val_castSucc]
  omega

omit [Fact p.Prime] in
theorem sum_le_of_measurable_lem_4 {κ : Type} (U : κ → Set ℝ) (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ matrix_linear_eq_lem_80 p) (a : κ → ℝ≥0)
    (T : Finset κ) : Measurable (∑ k ∈ T, a k • artinGaloisDef_1432 (U k)) ∧ ∃ B : ℝ≥0, ∀ μ, (∑ k ∈ T, a k • artinGaloisDef_1432 (U k)) μ ≤ B := by
  have hg : ∀ k, Measurable (artinGaloisDef_1432 (U k)) := fun k =>
    measurable_real_toNNReal.indicator (hU k).1.measurableSet
  have hb : ∀ k μ, artinGaloisDef_1432 (U k) μ ≤ (p : ℝ≥0) := by
    intro k μ
    by_cases hμ : μ ∈ U k
    · simp only [artinGaloisDef_1432, Set.indicator_of_mem hμ]
      have h := ((hU k).2 hμ).2
      exact Real.toNNReal_le_iff_le_coe.2 (by exact_mod_cast h.le)
    · simp [artinGaloisDef_1432, Set.indicator_of_notMem hμ]
  have hm := Finset.measurable_sum T (fun k _ => (hg k).const_smul (a k))
  have e : (∑ k ∈ T, a k • artinGaloisDef_1432 (U k)) = fun μ => ∑ k ∈ T, (a k • artinGaloisDef_1432 (U k)) μ := by
    funext μ
    exact Finset.sum_apply μ T _
  refine ⟨e ▸ hm, ⟨∑ k ∈ T, a k * p, fun μ => ?_⟩⟩
  rw [Finset.sum_apply]
  exact Finset.sum_le_sum fun k _ => by
    simp only [Pi.smul_apply, smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (hb k μ) zero_le

theorem sum_eq_zero_of_disjoint_lem_2 {κ : Type} (U : κ → Set ℝ) (hdisj : Pairwise (Function.onFun Disjoint U)) (a : κ → ℝ≥0)
    {T : Finset κ} {k : κ} (hk : k ∉ T) : ∀ μ ∈ U k, (∑ j ∈ T, a j • artinGaloisDef_1432 (U j)) μ = 0 := by
  intro μ hμ
  rw [Finset.sum_apply]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hjk : j ≠ k := fun h => hk (h ▸ hj)
  have h_log_height_le_hyp_6 : μ ∉ U j := fun h' => Set.disjoint_left.1 (hdisj hjk) h' hμ
  simp [artinGaloisDef_1432, Set.indicator_of_notMem h_log_height_le_hyp_6]

def convexMeasureDef_698 (r : ℕ) (U : Set ℝ) : AbsAbsStruct r := fun _ => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (artinGaloisDef_1432 U)

omit [W.IsDense] in
theorem convex_measure_prop_lem_972 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) :
    IsConvexMeasureEqPred56 1 (convexMeasureDef_698 r U) := fun _ =>
  AnalyticZeroFree.Cone.ConvexMeasureNs2132.convex_measure_prop_of_measurable_lem_18 (n := 1) hW hUo.measurableSet hUI (j := 1) le_rfl

theorem convex_measure_eq_lem_1804 {U : Set ℝ} {lam : ℝ≥0} (hUI : U ⊆ matrix_linear_eq_lem_80 p)
    (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (ι : ℕ ↪ ℕ) :
    AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem S 1 (convexMeasureDef_698 r U) (zmodDef_382 ι r) = S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1)) := by
  rw [PlacedTensorLiouville.MatrixLinearNs1650.MatrixLinearNs2396.supp_eq_lem_50, S.matrix_linear_exists_lem_846 h_step_hyp_7150.pf (fun _ => le_rfl)]
  simp only [AnalyticZeroFree.Cone.ideal_mem_of_mvpoly_poly_lem, WittSubspaceNs1120.deriv_norm_eq_zero_of_supp_lem]
  refine convex_measure_eq_lem_5068 fun α _ => ?_
  have hc : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (artinGaloisDef_1432 U) = artinGaloisDef_1432 U := by simpa using AnalyticZeroFree.Cone.ConvexMeasureNs2132.convex_measure_mem_lem_494 (p := p) hUI 1
  have hf : (fun ω => zmodDef_382 ι r ω α) = polynomial_rings_iff_lem_218 ι (MatrixLinearNs370.matrix_linear_exists_lem (1 : MatrixLinearNs806 p 0) (α : ℕ)) := by
    funext ω
    simp only [zmodDef_382, MatrixLinearNs580.matrix_linear_ne_zero_lem_858]
  rw [hf]
  simp [AnalyticZeroFree.primeZmodDef_20, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, hc, convexMeasureDef_698]

omit [W.IsDense] [Fact p.Prime] in
theorem convex_measure_eq_lem_474 (U : Set ℝ) (δ σ : ℝ≥0) :
    convexMeasureDef_104 r U δ σ = δ • convexMeasureDef_56 r 1 (artinGaloisDef_1432 U) + (σ - δ * (r : ℝ≥0) / 2) • convexMeasureDef_698 r U := by
  funext i j μ
  by_cases hj : j < 1
  · simp only [convexMeasureDef_104, convexMeasureDef_56, convexMeasureDef_698, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, hj, ite_true, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      nsmul_eq_mul, Pi.mul_apply, Pi.natCast_apply]
    ring
  · simp [convexMeasureDef_104, convexMeasureDef_56, convexMeasureDef_698, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, hj]

theorem convex_measure_eq_lem_638 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {U : Set ℝ} {lam : ℝ≥0} (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p)
    (h_step_hyp_7150 : ConvexMeasureSitesNs2 p (artinGaloisDef_1432 U) lam) (ι : ℕ ↪ ℕ) (δ σ : ℝ≥0) (w : Node2) :
    IsAbsZmodPropPred8 S 1 (convexMeasureDef_104 r U δ σ) (zmodDef_382 ι r) w =
      δ • IsAbsZmodPropPred8 S 1 (convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) (zmodDef_382 ι r) w ⊞₂ (σ - δ * (r : ℝ≥0) / 2) • S.IsMatrixLinearExistsPred640 (artinGaloisDef_1432 U) ι (low p 0 (r + 1)) := by
  have hU := ConvexMeasureNs560.convex_measure_prop_lem_216 (r := r) hW hUo hUI
  have hK := convex_measure_prop_lem_972 (r := r) hW hUo hUI
  have IsConvexMeasureExistsPred82 : MatrixLinearNs1134 (zmodDef_382 (p := p) ι r) := ConvexMeasureNs560.convex_measure_eq_lem_6850
  have h_step_hyp_58548 : IsConvexMeasureEqPred56 1 (δ • convexMeasureDef_56 r 1 (artinGaloisDef_1432 U)) := fun i => AnalyticZeroFree.ConvexMeasureNs682.convex_measure_eq_lem_5382 _ (hU i)
  have h_le_hyp_15204 : IsConvexMeasureEqPred56 1 ((σ - δ * (r : ℝ≥0) / 2) • convexMeasureDef_698 r U) := fun i => AnalyticZeroFree.ConvexMeasureNs682.convex_measure_eq_lem_5382 _ (hK i)
  rw [convex_measure_eq_lem_474, convex_measure_eq_lem_5826 S h_step_hyp_58548 h_le_hyp_15204 IsConvexMeasureExistsPred82, convex_measure_eq_lem_6202 S hU _ IsConvexMeasureExistsPred82, convex_measure_eq_lem_6202 S hK _ IsConvexMeasureExistsPred82,
    convex_measure_eq_lem_7518 S hK (fun _ => rfl) IsConvexMeasureExistsPred82, convex_measure_eq_lem_1804 S hUI h_step_hyp_7150]

theorem convex_measure_prop_lem_1210 (hW : AnalyticZeroFree.IsConvexMeasureIffPred8) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) (δ σ : ℝ≥0) :
    IsConvexMeasureEqPred56 1 (convexMeasureDef_104 r U δ σ) := by
  rw [convex_measure_eq_lem_474]
  intro i
  have hU := ConvexMeasureNs560.convex_measure_prop_lem_216 (r := r) hW hUo hUI i
  have hK := convex_measure_prop_lem_972 (r := r) hW hUo hUI i
  simp only [Pi.add_apply, Pi.smul_apply]
  exact AnalyticZeroFree.ConvexMeasureNs682.convex_measure_eq_lem_2504 (AnalyticZeroFree.ConvexMeasureNs682.convex_measure_eq_lem_5382 _ hU) (AnalyticZeroFree.ConvexMeasureNs682.convex_measure_eq_lem_5382 _ hK)

omit [Fact p.Prime] in
theorem convex_measure_le_lem_3486 {U : Set ℝ} (hUI : U ⊆ matrix_linear_eq_lem_80 p) (μ : ℝ) : (artinGaloisDef_1432 U μ : ℝ) ≤ p := by
  unfold artinGaloisDef_1432
  by_cases h : μ ∈ U
  · rw [Set.indicator_of_mem h]
    have h2 := (hUI h).2
    simp only [Real.coe_toNNReal']
    exact max_le h2.le (Nat.cast_nonneg p)
  · rw [Set.indicator_of_notMem h]
    simp

omit [Fact p.Prime] in
theorem integrable_prime_eq_zero_lem {U : Set ℝ} (hUI : U ⊆ matrix_linear_eq_lem_80 p) {μ : ℝ} (h : μ ∉ matrix_linear_eq_lem_80 p) : artinGaloisDef_1432 U μ = 0 := by
  unfold artinGaloisDef_1432
  exact Set.indicator_of_notMem (fun hm => h (hUI hm)) _

omit [Fact p.Prime] in
theorem integrable_eq_lem_32 {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ matrix_linear_eq_lem_80 p) :
    Integrable (fun μ => (artinGaloisDef_1432 U μ : ℝ) ^ 2) (zmodDef_38 p) := by
  have : IsFiniteMeasure (zmodDef_38 p) := MatrixLinearNs1650.ArtinGaloisNs1612.measurable_integral_le_lem
  have hm : Measurable (fun μ => (artinGaloisDef_1432 U μ : ℝ) ^ 2) := by
    unfold artinGaloisDef_1432
    exact ((measurable_real_toNNReal.indicator hUo.measurableSet).coe_nnreal_real).pow_const 2
  refine Integrable.of_bound hm.aestronglyMeasurable ((p : ℝ) ^ 2) (Filter.Eventually.of_forall fun μ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact pow_le_pow_left₀ (NNReal.coe_nonneg _) (convex_measure_le_lem_3486 hUI μ) 2

theorem convex_measure_eq_lem_860 {δ σ : ℝ≥0} (h : δ * (r : ℝ≥0) / 2 ≤ σ) (i : Fin (r + 1)) :
    ((δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2) : ℝ≥0) : ℝ) = (δ : ℝ) * ConvexMeasureNs188.rho r i + σ := by
  have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
  rw [NNReal.coe_add, NNReal.coe_mul, NNReal.coe_sub h, NNReal.coe_natCast, Nat.cast_sub hi]
  simp only [ConvexMeasureNs188.rho, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_natCast, NNReal.coe_ofNat]
  ring

theorem integral_prop_of_sum_lem {U : Set ℝ} (hUI : U ⊆ matrix_linear_eq_lem_80 p) {δ σ : ℝ≥0} (h : δ * (r : ℝ≥0) / 2 ≤ σ) :
    primeSumPrimeDef p 1 (convexMeasureDef_104 r U δ σ) (convexMeasureDef_104 r U δ σ) =
      ∑ i : Fin (r + 1), ((δ : ℝ) * ConvexMeasureNs188.rho r i + σ) ^ 2 * ∫ μ in matrix_linear_eq_lem_80 p, (artinGaloisDef_1432 U μ : ℝ) ^ 2 ∂zmodDef_38 p := by
  unfold primeSumPrimeDef
  refine Finset.sum_congr rfl fun i _ => ?_
  have h_eq_hyp_4572 : AnalyticZeroFree.core_arithmetic_prop_lem_2 p (convexMeasureDef_104 r U δ σ i 0) =
      (δ * ((r - (i : ℕ) : ℕ) : ℝ≥0) + (σ - δ * (r : ℝ≥0) / 2)) • artinGaloisDef_1432 U := by
    funext μ
    unfold AnalyticZeroFree.core_arithmetic_prop_lem_2 convexMeasureDef_104 AnalyticZeroFree.Cone.IsPrimeZmodLtPred4
    simp only [zero_lt_one, ite_true]
    by_cases hμ : μ ∈ matrix_linear_eq_lem_80 p
    · rw [Set.indicator_of_mem hμ]
    · rw [Set.indicator_of_notMem hμ]
      simp [integrable_prime_eq_zero_lem hUI hμ]
  simp only [AnalyticZeroFree.Cone.matrixMatrixDef_4, Finset.sum_range_one]
  rw [h_eq_hyp_4572]
  unfold primeIntegralPrimeDef
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero (fun μ hμ => by simp [integrable_prime_eq_zero_lem hUI hμ]),
    ← convex_measure_eq_lem_860 h i, ← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, smul_eq_mul, NNReal.coe_mul]
  ring

theorem sum_le_of_zmod_lem (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → ℝ≥0) :
    zmodZmodDef_106 N a * (r : ℝ≥0) / 2 ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := by
  have h1 := sum_le_lem_710 N a
  calc zmodZmodDef_106 N a * (r : ℝ≥0) / 2 ≤ (∑ v ∈ N, a v) * (r : ℝ≥0) / 2 := by gcongr
    _ = ∑ v ∈ N, (r : ℝ≥0) * a v / 2 := by rw [Finset.sum_mul, Finset.sum_div]; simp only [mul_comm]
    _ ≤ ∑ v ∈ N, (b v + (r : ℝ≥0) * a v / 2) := Finset.sum_le_sum fun v _ => le_add_self


theorem disjoint_sum_zmod_eq_zero_lem (N : Finset (OnePoint (ZMod p))) : zmodZmodDef_106 N (fun _ => (0 : ℝ≥0)) = 0 :=
  le_antisymm ((sum_le_lem_710 N _).trans (by simp)) zero_le

theorem sum_mem_of_disjoint_lem_6 {κ : Type} [Fintype κ] (U : κ → Set ℝ)
    (hdisj : Pairwise (Function.onFun Disjoint U)) (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → κ → ℝ≥0)
    {μ : ℝ} (hμ : μ ∈ matrix_linear_eq_lem_80 p) :
    ∑ i : Fin (r + 1), ((AnalyticZeroFree.Cone.zmodZmodDef_270 N (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k, a v k • artinGaloisDef_1432 (U k))) 0 μ : ℝ) *
        ConvexMeasureNs188.rho r i + ∑ v ∈ N, (((AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k, b v k • artinGaloisDef_1432 (U k))) 0 μ : ℝ) +
          r * ((AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k, a v k • artinGaloisDef_1432 (U k))) 0 μ : ℝ) / 2)) ^ 2 =
      ∑ k, ∑ i : Fin (r + 1), ((zmodZmodDef_106 N (fun v => a v k) : ℝ) * ConvexMeasureNs188.rho r i +
        ((∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2) : ℝ≥0) : ℝ)) ^ 2 * (artinGaloisDef_1432 (U k) μ : ℝ) ^ 2 := by
  classical
  have hm : μ.toNNReal ≠ 0 := by
    rw [Ne, Real.toNNReal_eq_zero, not_le]
    exact lt_trans zero_lt_one hμ.1
  simp only [AnalyticZeroFree.Cone.zmodZmodDef_270, AnalyticZeroFree.Cone.IsPrimeZmodLtPred4, zero_lt_one, ite_true, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul]
  by_cases h : ∃ k, μ ∈ U k
  · obtain ⟨linear_recurrence_eq_lem_476, core_arithmetic_exists_lem_758⟩ := h
    have hg : ∀ k, artinGaloisDef_1432 (U k) μ = if k = linear_recurrence_eq_lem_476 then μ.toNNReal else 0 := by
      intro k
      split_ifs with hk
      · subst hk
        unfold artinGaloisDef_1432
        rw [Set.indicator_of_mem core_arithmetic_exists_lem_758]
      · unfold artinGaloisDef_1432
        exact Set.indicator_of_notMem (fun hk' => Set.disjoint_left.mp (hdisj hk) hk' core_arithmetic_exists_lem_758) _
    simp only [hg, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hf : (fun v => a v linear_recurrence_eq_lem_476 * μ.toNNReal / μ.toNNReal) = fun v => a v linear_recurrence_eq_lem_476 := by
      funext v
      exact mul_div_cancel_right₀ _ hm
    rw [hf, Finset.sum_eq_single linear_recurrence_eq_lem_476 (fun k _ hk => by simp [hk]) (fun h => absurd (Finset.mem_univ linear_recurrence_eq_lem_476) h)]
    simp only [ite_true]
    refine Finset.sum_congr rfl fun i _ => ?_
    push_cast
    have hs : ∑ v ∈ N, ((b v linear_recurrence_eq_lem_476 : ℝ) * μ.toNNReal + r * ((a v linear_recurrence_eq_lem_476 : ℝ) * μ.toNNReal) / 2) =
        (μ.toNNReal : ℝ) * ∑ v ∈ N, ((b v linear_recurrence_eq_lem_476 : ℝ) + r * (a v linear_recurrence_eq_lem_476 : ℝ) / 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => ?_
      ring
    rw [hs]
    ring
  · simp only [not_exists] at h
    have hg : ∀ k, artinGaloisDef_1432 (U k) μ = 0 := fun k => by
      unfold artinGaloisDef_1432
      exact Set.indicator_of_notMem (h k) _
    simp only [hg, mul_zero, Finset.sum_const_zero, zero_div, disjoint_sum_zmod_eq_zero_lem, NNReal.coe_zero, add_zero,
      zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero]

theorem sum_le_of_disjoint_zmod_lem {κ : Type} [Fintype κ] (U : κ → Set ℝ) (hU : ∀ k, IsOpen (U k) ∧ U k ⊆ matrix_linear_eq_lem_80 p)
    (hdisj : Pairwise (Function.onFun Disjoint U)) (N : Finset (OnePoint (ZMod p))) (a b : OnePoint (ZMod p) → κ → ℝ≥0) :
    ∑ k, primeSumPrimeDef p 1 (convexMeasureDef_104 r (U k) (zmodZmodDef_106 N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2)))
        (convexMeasureDef_104 r (U k) (zmodZmodDef_106 N fun v => a v k) (∑ v ∈ N, (b v k + (r : ℝ≥0) * a v k / 2))) ≤
      bound p r N (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k, a v k • artinGaloisDef_1432 (U k)))
        (fun v => AnalyticZeroFree.Cone.IsPrimeZmodLtPred4 1 (∑ k, b v k • artinGaloisDef_1432 (U k))) 0 := by
  classical
  have h_step_hyp_47430 : MeasurableSet (matrix_linear_eq_lem_80 p) := AnalyticZeroFree.Cone.measurable_eq_lem_68
  have hint : ∀ k (c : ℝ), Integrable (fun μ => c * (artinGaloisDef_1432 (U k) μ : ℝ) ^ 2) ((zmodDef_38 p).restrict (matrix_linear_eq_lem_80 p)) :=
    fun k c => ((integrable_eq_lem_32 (hU k).1 (hU k).2).integrableOn).const_mul c
  apply le_of_eq
  unfold bound
  rw [setIntegral_congr_fun h_step_hyp_47430 (fun μ hμ => sum_mem_of_disjoint_lem_6 U hdisj N a b hμ),
    integral_finsetSum _ (fun k _ => integrable_finsetSum _ (fun i _ => hint k _))]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_prop_of_sum_lem (hU k).2 (sum_le_of_zmod_lem N _ _), integral_finsetSum _ (fun i _ => hint k _)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]

end ArtinDedekindLSeries.ConvexMeasureNs1080
