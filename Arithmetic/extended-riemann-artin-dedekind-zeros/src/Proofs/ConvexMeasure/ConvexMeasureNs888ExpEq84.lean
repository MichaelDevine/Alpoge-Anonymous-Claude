module

public import Proofs.ConvexMeasure.ArtinDedekindLSeriesCoreArithmeticNs2922
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeConvexMeasureEq
public import Proofs.CoreArithmetic.AnalyticZeroFreeCoreArithmeticMem
public import Proofs.ConvexMeasure.AnalyticZeroFreeSumIntegral
public import Proofs.ConvexMeasure.AnalyticZeroFreeExpMem20
public import Proofs.ConvexMeasure.AnalyticZeroFreeConvexMeasureNe
public import Proofs.CombinatoricsGraph.AnalyticZeroFreeAbsZmodStruct

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ArtinDedekindLSeries.ConvexMeasureNs1356.ConvexMeasureNs888

open AnalyticZeroFree PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666

theorem exp_eq_lem_84 {g : CoreArithmeticNs2422} (sc : CoreArithmeticNs3364) (s : WittSubspaceNs8 g) (hf : ∀ i, s.f i ≤ sc.n) {P : ℕ}
    (hP : 3 * Real.exp (g.K * g.η) ≤ P) :
    s.wittSubspaceDef_534 (g.β * Real.exp (g.K * g.η)) (expDef_66 sc g) P = s.expSumDef := by
  have hβ := g.val_fld_5168
  have hη := g.val_fld_6058
  have hE := Real.exp_pos ((g.K : ℝ) * g.η)
  have hP0 : (0 : ℝ) < P := lt_of_lt_of_le (by positivity) hP
  unfold WittSubspaceNs8.wittSubspaceDef_534 WittSubspaceNs8.expSumDef expDef_66
  rw [Finset.filter_true_of_mem]
  · refine Finset.sum_congr rfl fun i hi => ?_
    have h_step_hyp_53404 : i < g.K := Finset.mem_range.mp hi
    have matrix_linear_eq_lem_5150 : Real.exp ((i : ℝ) * g.η) ≤ Real.exp (g.K * g.η) := by
      apply Real.exp_le_exp.2
      have : (i : ℝ) ≤ g.K := by exact_mod_cast h_step_hyp_53404.le
      nlinarith
    have hfi : (s.f i : ℝ) ≤ sc.n := by exact_mod_cast hf i
    have h_lt_hyp_2190 : 0 ≤ g.β * Real.exp ((i : ℝ) * g.η) := mul_nonneg hβ.le (Real.exp_pos _).le
    have h1 : (s.f i : ℝ) * (g.β * Real.exp ((i : ℝ) * g.η)) ≤ sc.n * (g.β * Real.exp ((i : ℝ) * g.η)) :=
      mul_le_mul_of_nonneg_right hfi h_lt_hyp_2190
    have h2 : (sc.n : ℝ) * (g.β * Real.exp ((i : ℝ) * g.η)) ≤ sc.n * (g.β * Real.exp (g.K * g.η)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left matrix_linear_eq_lem_5150 hβ.le) (Nat.cast_nonneg _)
    have hle : (s.f i : ℝ) * (g.β * Real.exp ((i : ℝ) * g.η)) ≤ sc.n * g.β * Real.exp (g.K * g.η) := by
      have e : (sc.n : ℝ) * (g.β * Real.exp (g.K * g.η)) = sc.n * g.β * Real.exp (g.K * g.η) := by ring
      linarith
    rw [min_eq_left hle]
  · intro i _
    have h1 : 3 * (g.β * Real.exp (g.K * g.η)) / P ≤ g.β := by
      rw [div_le_iff₀ hP0]
      nlinarith
    have h2 : g.β ≤ g.β * Real.exp ((i : ℝ) * g.η) := by
      have : 1 ≤ Real.exp ((i : ℝ) * g.η) := Real.one_le_exp (by positivity)
      nlinarith
    linarith

theorem core_arithmetic_exists_lem_494 {g : CoreArithmeticNs2422} (s : WittSubspaceNs8 g) (hi : ℝ) (P : ℕ) : s.wittSubspaceDef_534 hi 0 P = 0 := by
  unfold WittSubspaceNs8.wittSubspaceDef_534
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [min_eq_right (mul_nonneg (Nat.cast_nonneg _) (mul_nonneg g.val_fld_5168.le (Real.exp_pos _).le)), mul_zero]

theorem IsPolynomialRingsLePred {g : CoreArithmeticNs2422} (s : WittSubspaceNs8 g) : s.Below (g.β * Real.exp (g.K * g.η)) := by
  intro i hi _ _
  have h1 : (i : ℝ) + 1 ≤ g.K := by exact_mod_cast Nat.succ_le_of_lt hi
  have h2 : ((i : ℝ) + 1) * g.η ≤ g.K * g.η := mul_le_mul_of_nonneg_right h1 g.val_fld_6058.le
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 h2) g.val_fld_5168.le

theorem card_le_lem_100 (w : CombinatoricsGraphNs232) {sc : CoreArithmeticNs3364} {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ}
    [∀ α, NeZero (q α)] {a : σ → ℕ → ℝ → ℝ≥0} (J : ∀ α, w.ConvexMeasureNs1206 sc (q α) (a α)) {g : CoreArithmeticNs2422}
    (ht : ∀ α, g.CoreArithmeticNs2604 (a α)) {z : ℝ} (hz : sc.n * (g.K * g.η) ≤ z) (he : 100 * sc.e * sc.T ≤ 1)
    (X : ∀ α, towerBound → ZMod (q α)) (hX : MatrixLinearNs1134 fun ω α => X α ω) :
    norm_integral_eq_of_measurable_lem (w.IsZmodEqPred2 J X) ≤ √(Fintype.card σ * (z + 1)) := by
  obtain ⟨hU, hI⟩ := (convex_measure_iff_lem_316 (E := fun α ω => X α ω)).mp hX
  have hc : ∀ α, ((J α).Y (X α)).integrable_integral_eq_of_tendsto_lem = 0 ∧ ConvexMeasureConeNs2 (X α) ((J α).Y (X α)) :=
    fun α => ⟨(J α).mean _ (hU α), (J α).fix _ (hU α)⟩
  obtain ⟨-, hn, -⟩ := IsMvpolyPolyEqPred34 hI hc hc
  have hper : ∀ α, norm_integral_eq_of_measurable_lem ((J α).Y (X α)) ^ 2 ≤ z + 1 := by
    intro α
    have h1 := CombinatoricsGraphNs232.ConvexMeasureNs1206.abs_le_of_zmod_lem w (J α) (hU α)
    have h2 := convex_measure_le_of_measurable_lem_44 (n := sc.n) (ht α) (J α).le_one (J α).convex_measure_eq_lem_2594.1
    have h3 := le_abs_self (norm_integral_eq_of_measurable_lem ((J α).Y (X α)) ^ 2 - sumIntegralDef sc.n (a α) (a α))
    linarith
  have h2 : norm_integral_eq_of_measurable_lem (w.IsZmodEqPred2 J X) ^ 2 ≤ Fintype.card σ * (z + 1) := by
    rw [show w.IsZmodEqPred2 J X = core_arithmetic_prop_lem_1546 Finset.univ (fun α => (J α).Y (X α)) from rfl, hn]
    calc _ ≤ ∑ _α : σ, (z + 1) := Finset.sum_le_sum fun α _ => hper α
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  calc norm_integral_eq_of_measurable_lem (w.IsZmodEqPred2 J X) = √(norm_integral_eq_of_measurable_lem (w.IsZmodEqPred2 J X) ^ 2) := (Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)).symm
    _ ≤ _ := Real.sqrt_le_sqrt h2

variable (w : CombinatoricsGraphNs232) {σ : Type} [Fintype σ] [DecidableEq σ] {q : σ → ℕ} [∀ α, NeZero (q α)]

theorem zmod_eq_zero_of_prime_lem_2 {N : ℕ} (Ω : σ → ℕ) (P : Nat.Primes) (X : ∀ k : σ × Fin N, towerBound → ZMod (q k.1))
    (hX : MatrixLinearNs1134 fun ω k => X k ω) (r : σ × Fin N → ℝ≥0) (k : σ × Fin N) :
    (r k • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))).integrable_integral_eq_of_tendsto_lem = 0 ∧
      ConvexMeasureConeNs2 (X k) (r k • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ∧
      Loc (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) ∧
      IsConvexMeasureEqPred184 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) (X k) := by
  obtain ⟨hU, -⟩ := (convex_measure_iff_lem_316 (E := fun k ω => X k ω)).mp hX
  have h_eq_hyp_9734 : IsConvexMeasureEqPred184 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) (X k) := by
    intro ω ω' h
    dsimp only
    rw [h]
  have hL : Loc (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) := Loc.convex_measure_eq_lem_7476 (hU k).1 h_eq_hyp_9734
  have hm : (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))).integrable_integral_eq_of_tendsto_lem = 0 :=
    (w.A.toConvexMeasureNs210.convex_measure_eq_zero_lem_364 (convex_measure_eq_lem_3392 hL)).1
  refine ⟨by rw [FilteredRingGrading.integral_le_lem_12, hm, mul_zero], (closed_abs_eq_lem_2 _).1.smul _ _ ((convex_measure_eq_lem_6708 hL).mono h_eq_hyp_9734), hL, h_eq_hyp_9734⟩

theorem zmod_mem_of_prime_lem_2 (N : ℕ) (t : ℝ) (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ)
    (X : ∀ k : σ × Fin N, towerBound → ZMod (q k.1)) (hX : MatrixLinearNs1134 fun ω k => X k ω) :
    w.core_arithmetic_eq_lem_2 N t Ω P A X = core_arithmetic_prop_lem_1546 Finset.univ fun k : σ × Fin N =>
      (if k.1 ∈ A then t else 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1)) := by
  classical
  obtain ⟨-, hI⟩ := (convex_measure_iff_lem_316 (E := fun k ω => X k ω)).mp hX
  have hc : ∀ k : σ × Fin N, ConvexMeasureConeNs14 ((if k.1 ∈ A then t else 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ∧
      ConvexMeasureConeNs2 (X k) ((if k.1 ∈ A then t else 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) := by
    intro k
    obtain ⟨h1, h2, -, -⟩ := zmod_eq_zero_of_prime_lem_2 w Ω P X hX (fun k => (if k.1 ∈ A then t else 0).toNNReal) k
    exact ⟨convex_measure_mem_lem_406 w.A.prod h1, h2⟩
  obtain ⟨K, hK, hmem, -⟩ := convex_measure_mem_lem_294 hI hc
  have hsplit : (Finset.univ : Finset (σ × Fin N)) =
      Finset.univ.filter (fun k : σ × Fin N => k.1 ∈ A) ∪ Finset.univ.filter (fun k : σ × Fin N => ¬ k.1 ∈ A) :=
by
    ext k
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    exact em _
  rw [hsplit, core_arithmetic_eq_of_disjoint_lem_2 hK (Finset.disjoint_filter.2 fun _ _ h1 h2 => h2 h1) (fun k _ => hmem k)]
  have h0 : core_arithmetic_prop_lem_1546 (Finset.univ.filter fun k : σ × Fin N => ¬ k.1 ∈ A) (fun k : σ × Fin N =>
      (if k.1 ∈ A then t else 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
        (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) = 0 := by
    rw [convex_measure_eq_lem_5068 (v := fun _ => (0 : w.A.M.F)) fun k hk => by
      rw [if_neg (Finset.mem_filter.mp hk).2, Real.toNNReal_zero, CoreArithmeticNs3666.convex_measure_eq_zero_lem_22]]
    exact convex_measure_eq_zero_lem_460 _
  rw [h0, convex_measure_eq_lem_2852]
  unfold CombinatoricsGraphNs232.core_arithmetic_eq_lem_2
  exact convex_measure_eq_lem_5068 fun k hk => by rw [if_pos (Finset.mem_filter.mp hk).2]

theorem log_sqrt_eq_zero_of_prime_lem (N : ℕ) {t : ℝ} (ht : 0 ≤ t) (Ω : σ → ℕ) (P : Nat.Primes) (A : Finset σ)
    (X : ∀ k : σ × Fin N, towerBound → ZMod (q k.1)) (hX : MatrixLinearNs1134 fun ω k => X k ω) {z : ℝ}
    (h_step_hyp_21172 : 0 ≤ z) (hq : ∀ α, Real.log (q α) ≤ z) :
    norm_integral_eq_of_measurable_lem (w.core_arithmetic_eq_lem_2 N t Ω P A X) ≤ t * √(Fintype.card σ * N * z) := by
  classical
  rw [zmod_mem_of_prime_lem_2 w N t Ω P A X hX]
  obtain ⟨hU, hI⟩ := (convex_measure_iff_lem_316 (E := fun k ω => X k ω)).mp hX
  have hc := fun k => zmod_eq_zero_of_prime_lem_2 w Ω P X hX (fun k => (if k.1 ∈ A then t else 0).toNNReal) k
  obtain ⟨-, hn, -⟩ := IsMvpolyPolyEqPred34 hI (fun k => ⟨(hc k).1, (hc k).2.1⟩) (fun k => ⟨(hc k).1, (hc k).2.1⟩)
  have hper : ∀ k : σ × Fin N, norm_integral_eq_of_measurable_lem ((if k.1 ∈ A then t else 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
      (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤ t ^ 2 * z := by
    intro k
    obtain ⟨-, -, hL, h_eq_hyp_9734⟩ := hc k
    have h_le_hyp_1782 := log_card_sum_le_lem_82 (hU k).1 h_eq_hyp_9734
    have h_step_hyp_49376 : H (X k) ≤ Real.log (Fintype.card (ZMod (q k.1))) := AnalyticZeroFree.log_card_sum_le_lem_20 (hU k).1
    rw [ZMod.card] at h_step_hyp_49376
    have val_fld_2760 : norm_integral_eq_of_measurable_lem (IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤ z := by
      rw [convex_measure_eq_lem_5852 hL]; linarith [hq k.1]
    have hs : (((if k.1 ∈ A then t else 0).toNNReal : ℝ≥0) : ℝ) ≤ t := by
      split_ifs <;> simp [ht]
    have hs0 : (0 : ℝ) ≤ ((if k.1 ∈ A then t else 0).toNNReal : ℝ≥0) := NNReal.coe_nonneg _
    rw [convex_measure_eq_lem_6884, mul_pow]
    have det_eq_lem_132 : (((if k.1 ∈ A then t else 0).toNNReal : ℝ≥0) : ℝ) ^ 2 ≤ t ^ 2 := pow_le_pow_left₀ hs0 hs 2
    exact mul_le_mul det_eq_lem_132 val_fld_2760 (sq_nonneg _) (sq_nonneg _)
  have h2 : norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal • IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210
      (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2 ≤
        (t * √(Fintype.card σ * N * z)) ^ 2 := by
    rw [hn]
    calc _ ≤ ∑ _k : σ × Fin N, t ^ 2 * z := Finset.sum_le_sum fun k _ => hper k
      _ = t ^ 2 * (Fintype.card σ * N * z) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
      _ = (t * √(Fintype.card σ * N * z)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by positivity)]
  calc _ = √(norm_integral_eq_of_measurable_lem (core_arithmetic_prop_lem_1546 Finset.univ fun k : σ × Fin N => (if k.1 ∈ A then t else 0).toNNReal •
        IsMvpolyPolyIdealEqZeroPred12 w.A.toConvexMeasureNs210 (fun ω => (((X k ω).val : ZMod (P : ℕ)), (X k ω).val / Ω k.1))) ^ 2) :=
        (Real.sqrt_sq (convex_measure_eq_zero_lem_728 _)).symm
    _ ≤ √((t * √(Fintype.card σ * N * z)) ^ 2) := Real.sqrt_le_sqrt h2
    _ = t * √(Fintype.card σ * N * z) := Real.sqrt_sq (mul_nonneg ht (Real.sqrt_nonneg _))

end ArtinDedekindLSeries.ConvexMeasureNs1356.ConvexMeasureNs888
