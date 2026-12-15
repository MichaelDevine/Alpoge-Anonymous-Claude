module
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart12
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618PrimeLe20
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618TendstoLogMem
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure534
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart38
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGalois82
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure892
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618CardLe910
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasurePrimePart4
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart6

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace AnalyticZeroFree
namespace ConvexMeasureNs1278
open AnalyticZeroFree.WittSubspaceNs8

section IsMatrixLinearExistsPred78
variable {w : CombinatoricsGraphNs232} {κ : ℕ} {ω : ConvexMeasureNs10} {g : CoreArithmeticNs2422} {L m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA artinGaloisDef_970 : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]



theorem artin_galois_le_lem_558 (h_le_hyp_14146 : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) :
    (1 : ℝ) ≤ m ∧ ℓ ≤ m ∧ (m : ℝ) ^ 3 ≤ S ∧ (m : ℝ) ^ 3 ≤ wd ∧ ((2 : ℝ) ^ h) ^ 2 ≤ S := by
  have hm : (1 : ℝ) ≤ m := le_trans (by norm_num) h_le_hyp_14146.m_ge
  have hκ := h_le_hyp_14146.prop_fld_1102
  have h_le_hyp_13276 : (1 : ℝ) ≤ 200 * ℓ := by linarith [h_le_hyp_14146.prop_fld_920]
  have hℓ : ℓ ≤ m := by
    calc ℓ ≤ 200 * ℓ := by linarith [h_le_hyp_14146.prop_fld_920]
      _ ≤ (200 * ℓ) ^ κ := le_self_pow₀ h_le_hyp_13276 (by omega)
      _ ≤ m := h_le_hyp_14146.prop_fld_428
  have val_fld_3972 : (m : ℝ) ^ 3 ≤ S := (pow_le_pow_right₀ hm (by omega)).trans h_le_hyp_14146.prop_fld_1016
  have hS1 : (1 : ℝ) ≤ S := le_trans (one_le_pow₀ hm) val_fld_3972
  have h_deriv_hyp_20 : (m : ℝ) ^ 3 ≤ wd :=
    val_fld_3972.trans ((le_self_pow₀ hS1 (by norm_num)).trans (core_arithmetic_le_lem_6372 h_le_hyp_14146))
  refine ⟨hm, hℓ, val_fld_3972, h_deriv_hyp_20, ?_⟩
  have hA := h_le_hyp_14146.core_arithmetic_le_lem_2526
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ 2 ^ h := by positivity
  calc ((2 : ℝ) ^ h) ^ 2 ≤ (2 * (m : ℝ) ^ 6) ^ 2 := by gcongr
    _ = 4 * (m : ℝ) ^ 12 := by ring
    _ ≤ (m : ℝ) ^ 13 := by
      have : (4 : ℝ) ≤ m := le_trans (by norm_num) h_le_hyp_14146.m_ge
      have h12 : (0 : ℝ) ≤ (m : ℝ) ^ 12 := by positivity
      calc 4 * (m : ℝ) ^ 12 ≤ m * (m : ℝ) ^ 12 := by gcongr
        _ = (m : ℝ) ^ 13 := by ring
    _ ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm (by omega)
    _ ≤ S := h_le_hyp_14146.prop_fld_1016

theorem artin_galois_le_lem_3572 (h_le_hyp_14146 : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) :
    ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
  obtain ⟨hm, -, -, h_deriv_hyp_20, -⟩ := artin_galois_le_lem_558 h_le_hyp_14146
  have h_eq_hyp_7906 : 0 ≤ wd := le_trans (by positivity) h_deriv_hyp_20
  have h_step_hyp_7750 : 0 ≤ 200 * ℓ := by linarith [h_le_hyp_14146.prop_fld_920]
  have h_ne_zero_hyp_1368 : (0 : ℝ) ≤ 2 ^ h := by positivity
  have h7 : (m : ℝ) ^ 7 ≤ wd ^ 3 :=
    calc (m : ℝ) ^ 7 ≤ (m : ℝ) ^ 9 := pow_le_pow_right₀ hm (by norm_num)
      _ = ((m : ℝ) ^ 3) ^ 3 := by ring
      _ ≤ wd ^ 3 := by gcongr
  calc ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ
      ≤ (2 * (m : ℝ) ^ 6) ^ 2 * m * (m * wd) * m := by
        gcongr
        · exact h_le_hyp_14146.core_arithmetic_le_lem_2526
        · exact h_le_hyp_14146.prop_fld_428
    _ = 4 * (m : ℝ) ^ 8 * wd * (m : ℝ) ^ 7 := by ring
    _ ≤ 4 * (m : ℝ) ^ 8 * wd * wd ^ 3 := by gcongr
    _ ≤ (4 * ((m : ℝ) ^ 2 * wd)) ^ 4 := by
      have : 0 ≤ (m : ℝ) ^ 8 * wd ^ 4 := by positivity
      nlinarith
    _ ≤ G := h_le_hyp_14146.prop_fld_36

theorem artin_galois_prop_of_prime_card_lem_20 (h_le_hyp_14146 : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd) {ι : Type} [Fintype ι]
    {a : Nat.Primes → ι → ℕ → ℝ → ℝ≥0} (hc : (Fintype.card ι : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2)
    (hst : ∀ P ∈ ω.S, ∀ x, ConvexMeasureNs1910 (2 * m) (a P x)) (hle : ∀ P x i μ, (a P x i μ : ℝ) ≤ 1) :
    ConvexMeasureShapesNs ω S (2 * m) a := by
  obtain ⟨hm, hℓ, val_fld_3972, -, h_step_hyp_146⟩ := artin_galois_le_lem_558 h_le_hyp_14146
  have hS1 : (1 : ℝ) ≤ S := le_trans (one_le_pow₀ hm) val_fld_3972
  refine ⟨fun P hP => ⟨hst P hP, fun x i μ => (hle P x i μ).trans hS1⟩, hc.trans h_step_hyp_146, fun P hP => ?_⟩
  have diff_on_diff_exists_lem_8 := h_le_hyp_14146.log_le_fld_20 P hP
  have h_log_le_hyp_998 : 0 ≤ Real.log (P : ℕ) := Real.log_nonneg (by exact_mod_cast P.2.one_lt.le)
  push_cast
  calc 2 * (m : ℝ) * Real.log (P : ℕ) ≤ 2 * m * m := by gcongr; exact diff_on_diff_exists_lem_8.trans hℓ
    _ ≤ (m : ℝ) ^ 3 := by
      have : (2 : ℝ) ≤ m := le_trans (by norm_num) h_le_hyp_14146.m_ge
      have : (0 : ℝ) ≤ m * m := by positivity
      nlinarith
    _ ≤ S := val_fld_3972

theorem convex_measure_eq_zero_lem_84 (A α : ℕ) {x y : ℝ} (hxy : x ≤ y) : absDef_2 A α x ≤ absDef_2 A α y := by
  unfold absDef_2
  exact min_le_min le_rfl (max_le_max (by gcongr) le_rfl)

theorem convex_measure_eq_zero_lem_852 {x y z : ℝ≥0} (h : min 1 (x + y + z) = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  have h1 : x + y + z = 0 := by
    rcases min_choice (1 : ℝ≥0) (x + y + z) with h' | h'
    · rw [h'] at h; exact absurd h one_ne_zero
    · rwa [h'] at h
  obtain ⟨hxy, hz⟩ := add_eq_zero.mp h1
  obtain ⟨hx, hy⟩ := add_eq_zero.mp hxy
  exact ⟨hx, hy, hz⟩

theorem convex_measure_le_lem_1802 (B₁ : ℕ) : 0 ≤ logDef_4 B₁ := by
  unfold logDef_4
  have : (1 : ℝ) ≤ (convexMeasureDef_900 B₁ : ℝ) := by unfold convexMeasureDef_900; norm_cast; omega
  have := Real.log_nonneg this
  linarith

theorem convex_measure_eq_lem_4270 (hT : ExpStruct32 g L m (2 ^ h) k wd r iA artinGaloisDef_970) (α a : Fin (2 ^ h)) :
    ConvexMeasureNs1910 (2 * m) (fun i μ =>
      (absDef_2 (2 ^ h) a (logSumDef_16 m k wd (r α) μ i / logDef_4 (convexMeasureDef_534 m))).toNNReal) := by
  refine ⟨fun i => ?_, ⟨1, fun i μ => ?_⟩, fun i μ => ?_, fun i hi => ?_⟩
  · have hc : Continuous (absDef_2 (2 ^ h) a) := by
      unfold absDef_2; fun_prop
    exact (hc.measurable.comp ((cont_eq_of_measurable_lem m k wd (r α) i).div_const _)).real_toNNReal
  · have : absDef_2 (2 ^ h) a (logSumDef_16 m k wd (r α) μ i / logDef_4 (convexMeasureDef_534 m)) ≤ 1 := by
      unfold absDef_2; exact min_le_left _ _
    simpa using this
  · apply Real.toNNReal_le_toNNReal
    apply convex_measure_eq_zero_lem_84
    exact div_le_div_of_nonneg_right (measurable_eq_lem_80 m k wd (r α) μ (Nat.le_succ i))
      (convex_measure_le_lem_1802 _)
  · funext μ
    have hj := congrFun ((convex_measure_prop_lem_1340 (ℓ := 0) hT α a).2.2.2 i hi) μ
    exact (convex_measure_eq_zero_lem_852 hj).1

theorem artin_galois_prop_of_prime_lem_2 (h_le_hyp_14146 : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd)
    (hT : ExpStruct32 g L m (2 ^ h) k wd r iA artinGaloisDef_970) (h_step_hyp_6698 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : ConvexMeasureNs1712 κ ω m ℓ S wd (2 * m) q)
    (H : ∀ α : Fin (2 ^ h), w.ConvexMeasureNs74 ω S (2 * m) (fun (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
          (absDef_2 (2 ^ h) a (logSumDef_16 m k wd (r α) μ i / logDef_4 (convexMeasureDef_534 m))).toNNReal) (fun _ => q)
        ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) ((m : ℝ) ^ 30)⁻¹) :
    w.ConvexMeasureNs74 ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) i μ =>
              (absDef_2 (2 ^ h) (h_step_hyp_6698 x).2 (logSumDef_16 m k wd (r (h_step_hyp_6698 x).1) μ i / logDef_4 (convexMeasureDef_534 m))).toNNReal)
        (fun _ => q) ((2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) + S ^ 31)
        ((2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, h_deriv_hyp_20, h_step_hyp_146⟩ := artin_galois_le_lem_558 h_le_hyp_14146
  have h_eq_hyp_7906 : 0 ≤ wd := le_trans (by positivity) h_deriv_hyp_20
  have h_step_hyp_7750 : 0 ≤ 200 * ℓ := by linarith [h_le_hyp_14146.prop_fld_920]
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have h_eq_hyp_7448 := artin_galois_le_lem_3572 h_le_hyp_14146
  have hB1 : (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    refine le_trans ?_ h_eq_hyp_7448
    have : 0 ≤ (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ := by positivity
    nlinarith
  have hcast : ((2 ^ h : ℕ) : ℝ) = (2 : ℝ) ^ h := by push_cast; rfl
  have h_sum_hyp_226 : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ =
      (2 : ℝ) ^ h * ((2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ) := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h_sum_hyp_76 : ∑ _a : Fin (2 ^ h), ((m : ℝ) ^ 30)⁻¹ = (2 : ℝ) ^ h * ((m : ℝ) ^ 30)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hBs : ∑ _a : Fin (2 ^ h), (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ ≤ G := by
    rw [h_sum_hyp_226]; refine le_trans (le_of_eq ?_) h_eq_hyp_7448; ring
  have he : ((m : ℝ) ^ 30)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have h_not_hyp_146 : ∀ (α : Fin (2 ^ h)) (P : Nat.Primes) (a : Fin (2 ^ h)) (i : ℕ) (μ : ℝ),
      (((absDef_2 (2 ^ h) a (logSumDef_16 m k wd (r α) μ i / logDef_4 (convexMeasureDef_534 m))).toNNReal : ℝ≥0) : ℝ) ≤ 1 := by
    intro α P a i μ
    have : absDef_2 (2 ^ h) a (logSumDef_16 m k wd (r α) μ i / logDef_4 (convexMeasureDef_534 m)) ≤ 1 := by
      unfold absDef_2; exact min_le_left _ _
    simpa using this
  have h_le_hyp_12154 : (((2 ^ h : ℕ) : ℝ)) ^ 2 ≤ S := by rw [hcast]; exact h_step_hyp_146
  have mvpoly_poly_tot_deg_le_lem_206 := CombinatoricsGraphNs232.ConvexMeasureNs74.sum_prod_mem_of_mvpoly_poly_lem (w := w) h_le_hyp_14146.artin_galois_eq_lem_2404 (n := 2 * m) (A := 2 ^ h) h_le_hyp_12154
    (s := fun α (_ : Nat.Primes) (a : Fin (2 ^ h)) i μ =>
      (absDef_2 (2 ^ h) a (logSumDef_16 m k wd (r α) μ i / logDef_4 (convexMeasureDef_534 m))).toNNReal)
    (q := fun _ _ => q) (B := fun _ => (2 : ℝ) ^ h * m * (m * wd) * (200 * ℓ) ^ κ)
    (e := fun _ => ((m : ℝ) ^ 30)⁻¹) (fun _ => hB1) hBs (fun _ => he)
    (fun α _ _ a => convex_measure_eq_lem_4270 hT α a) h_not_hyp_146 (artin_galois_le_of_card_lem_28 h_le_hyp_14146 hq _).1 H
  have hst : ConvexMeasureShapesNs ω S (2 * m) (fun (_ : Nat.Primes) (x : Fin (2 ^ h) × Fin (2 ^ h)) i μ =>
      (absDef_2 (2 ^ h) x.1 (logSumDef_16 m k wd (r x.2) μ i / logDef_4 (convexMeasureDef_534 m))).toNNReal) := by
    refine artin_galois_prop_of_prime_card_lem_20 h_le_hyp_14146 ?_ (fun _ _ x => convex_measure_eq_lem_4270 hT x.2 x.1) (fun P x => h_not_hyp_146 x.2 P x.1)
    simp only [Fintype.card_prod, Fintype.card_fin]; push_cast; rw [sq]
  have core_arithmetic_eq_of_has_deriv_lem_2 := ConvexMeasureNs618.convex_measure_prop_of_prime_lem_52 (w := w) ((Equiv.prodComm _ _).trans h_step_hyp_6698.symm) (q := fun _ : σ => q)
    (p := fun _ => q) (fun _ => rfl)
    (a' := fun (_ : Nat.Primes) (x : σ) i μ =>
      (absDef_2 (2 ^ h) (h_step_hyp_6698 x).2 (logSumDef_16 m k wd (r (h_step_hyp_6698 x).1) μ i / logDef_4 (convexMeasureDef_534 m))).toNNReal)
    hst (fun P _ y => by simp [Equiv.prodComm]) mvpoly_poly_tot_deg_le_lem_206
  refine CombinatoricsGraphNs232.ConvexMeasureNs74.mono' core_arithmetic_eq_of_has_deriv_lem_2 ?_ ?_
  · rw [h_sum_hyp_226]
  · rw [h_sum_hyp_76]

theorem disjoint_le_lem_18 (g : CoreArithmeticNs2422) {i j : ℕ} (hij : i < j) : Disjoint (g.absDef_114 i) (g.absDef_114 j) := by
  unfold CoreArithmeticNs2422.absDef_114
  rw [Set.disjoint_left]
  rintro μ ⟨-, h1⟩ ⟨h2, -⟩
  have hij' : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
  have : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (j * g.η) := by
    have := g.val_fld_5168
    have := g.val_fld_6058
    gcongr
  linarith

theorem convex_measure_le_lem_3552 {L : ℕ} (t : TowerConstants g L) (iA d : ℕ) (μ : ℝ) :
    t.IsSumLtPred4 iA d μ ≤ 1 := by
  unfold TowerConstants.IsSumLtPred4
  calc ∑ i ∈ Finset.range iA, (if d < t.card_le_lem_910 i then (g.absDef_114 i).indicator 1 μ else 0)
      ≤ ∑ i ∈ Finset.range iA, (g.absDef_114 i).indicator (1 : ℝ → ℝ≥0) μ :=
        Finset.sum_le_sum fun i _ => by split_ifs <;> simp
    _ ≤ 1 := by
      by_cases hμ : ∃ i ∈ Finset.range iA, μ ∈ g.absDef_114 i
      · obtain ⟨i₀, hi₀, h_step_hyp_59446⟩ := hμ
        have coeff_ne_zero_of_val_lem : ∀ j ∈ Finset.range iA, j ≠ i₀ → (g.absDef_114 j).indicator (1 : ℝ → ℝ≥0) μ = 0 := by
          intro j _ hj
          apply Set.indicator_of_notMem
          intro h_log_height_le_hyp_6
          rcases lt_or_gt_of_ne hj with h' | h'
          · exact Set.disjoint_left.mp (disjoint_le_lem_18 g h') h_log_height_le_hyp_6 h_step_hyp_59446
          · exact Set.disjoint_left.mp (disjoint_le_lem_18 g h') h_step_hyp_59446 h_log_height_le_hyp_6
        rw [Finset.sum_eq_single_of_mem i₀ hi₀ coeff_ne_zero_of_val_lem]
        simp [Set.indicator_of_mem h_step_hyp_59446]
      · push Not at hμ
        rw [Finset.sum_eq_zero (fun i hi => Set.indicator_of_notMem (hμ i hi) _)]
        exact zero_le_one

theorem convex_measure_prop_lem_912 (hT : ExpStruct32 g L m (2 ^ h) k wd r iA artinGaloisDef_970) (α a : Fin (2 ^ h)) :
    ConvexMeasureNs1910 (2 * m) ((convexMeasureDef_330 hT α a α.isLt).IsSumLtPred4 L) := by
  refine ⟨fun d => ?_, ⟨1, fun d μ => convex_measure_le_lem_3552 _ _ _ _⟩, fun d μ => ?_, fun d hd => ?_⟩
  · unfold TowerConstants.IsSumLtPred4
    refine Finset.measurable_sum _ (fun i _ => ?_)
    split_ifs
    · exact measurable_one.indicator (by unfold CoreArithmeticNs2422.absDef_114; exact measurableSet_Ioc)
    · exact measurable_const
  · unfold TowerConstants.IsSumLtPred4
    refine Finset.sum_le_sum fun i _ => ?_
    by_cases h1 : d + 1 < (convexMeasureDef_330 hT α a α.isLt).card_le_lem_910 i
    · have h2 : d < (convexMeasureDef_330 hT α a α.isLt).card_le_lem_910 i := by omega
      simp [h1, h2]
    · simp [h1]
  · funext μ
    have hj := congrFun ((convex_measure_prop_lem_1340 (ℓ := 0) hT α a).2.2.2 d hd) μ
    exact (convex_measure_eq_zero_lem_852 hj).2.2

theorem prime_prop_lem_42 (h_le_hyp_14146 : ConvexMeasureNs680 κ ω g L m h k Y ℓ S G wd)
    (hT : ExpStruct32 g L m (2 ^ h) k wd r iA artinGaloisDef_970) (h_step_hyp_6698 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) {q : ℕ} [NeZero q]
    (hq : ConvexMeasureNs1712 κ ω m ℓ S wd (2 * m) q)
    (H : ∀ x : σ, w.ConvexMeasureNs74 ω S (2 * m) (fun (_ : Nat.Primes) (_ : Unit) =>
        (convexMeasureDef_330 hT (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2 (h_step_hyp_6698 x).1.isLt).IsSumLtPred4 L) (fun _ => q) (m * wd) ((m : ℝ) ^ 38)⁻¹) :
    w.ConvexMeasureNs74 ω S (2 * m) (fun (_ : Nat.Primes) (x : σ) =>
        (convexMeasureDef_330 hT (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2 (h_step_hyp_6698 x).1.isLt).IsSumLtPred4 L) (fun _ => q)
      (Fintype.card σ * (m * wd) + S ^ 31) (Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ + 1 / S) := by
  obtain ⟨hm, -, -, h_deriv_hyp_20, h_step_hyp_146⟩ := artin_galois_le_lem_558 h_le_hyp_14146
  have h_eq_hyp_7906 : 0 ≤ wd := le_trans (by positivity) h_deriv_hyp_20
  have h_le_hyp_13276 : (1 : ℝ) ≤ (200 * ℓ) ^ κ := one_le_pow₀ (by linarith [h_le_hyp_14146.prop_fld_920])
  have hA1 : (1 : ℝ) ≤ 2 ^ h := one_le_pow₀ (by norm_num)
  have h_eq_hyp_7448 := artin_galois_le_lem_3572 h_le_hyp_14146
  have hcard : (Fintype.card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_congr h_step_hyp_6698, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have hsum : ∑ _x : σ, (m : ℝ) * wd = Fintype.card σ * (m * wd) := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_sum_hyp_76 : ∑ _x : σ, ((m : ℝ) ^ 38)⁻¹ = Fintype.card σ * ((m : ℝ) ^ 38)⁻¹ := by
    simp [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hBs : ∑ _x : σ, (m : ℝ) * wd ≤ G := by
    rw [hsum, hcard]
    refine le_trans ?_ h_eq_hyp_7448
    have h0 : 0 ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) := by positivity
    calc ((2 : ℝ) ^ h) ^ 2 * (m * wd) = ((2 : ℝ) ^ h) ^ 2 * (m * wd) * 1 * 1 := by ring
      _ ≤ ((2 : ℝ) ^ h) ^ 2 * (m * wd) * m * (200 * ℓ) ^ κ := by gcongr
      _ = ((2 : ℝ) ^ h) ^ 2 * m * (m * wd) * (200 * ℓ) ^ κ := by ring
  have hB : (m : ℝ) * wd ≤ G := by
    refine le_trans ?_ hBs
    rw [hsum, hcard]
    have : (1 : ℝ) ≤ ((2 : ℝ) ^ h) ^ 2 := one_le_pow₀ hA1
    have h0 : 0 ≤ (m : ℝ) * wd := by positivity
    nlinarith
  have he : ((m : ℝ) ^ 38)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (one_le_pow₀ hm)
  have hσ : (Fintype.card σ : ℝ) ≤ S := hcard ▸ h_step_hyp_146
  have hsg := CombinatoricsGraphNs232.ConvexMeasureNs74.convex_measure_prop_of_prime_card_lem_2 (w := w) h_le_hyp_14146.artin_galois_eq_lem_2404 (n := 2 * m) hσ
    (s := fun x (_ : Nat.Primes) => (convexMeasureDef_330 hT (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2 (h_step_hyp_6698 x).1.isLt).IsSumLtPred4 L)
    (q := fun _ => q) (B := fun _ => (m : ℝ) * wd) (e := fun _ => ((m : ℝ) ^ 38)⁻¹)
    (fun _ => hB) hBs (fun _ => he) (fun x _ _ => convex_measure_prop_lem_912 hT (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2)
    (fun x _ d μ => by exact_mod_cast convex_measure_le_lem_3552 _ L d μ) (artin_galois_le_of_card_lem_28 h_le_hyp_14146 hq σ).1 H
  refine CombinatoricsGraphNs232.ConvexMeasureNs74.mono' hsg ?_ ?_
  · rw [hsum]
  · rw [h_sum_hyp_76]

end IsMatrixLinearExistsPred78

end ConvexMeasureNs1278
end AnalyticZeroFree
