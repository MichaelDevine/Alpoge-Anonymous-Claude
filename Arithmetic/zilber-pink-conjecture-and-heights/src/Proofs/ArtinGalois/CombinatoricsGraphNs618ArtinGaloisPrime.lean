module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisNs2920
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogExpPrime
public import Proofs.ArtinGalois.CombinatoricsGraphNs618LogSqrtExists
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogExpSqrt
public import Proofs.ArtinGalois.CombinatoricsGraphNs618PrimeLe20
public import Proofs.ArtinGalois.CombinatoricsGraphNs618TendstoLogMem
public import Proofs.ArtinGalois.CombinatoricsGraphNs618PrimeEqGalois
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisLePart41
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureExp
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasure446
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ConvexMeasureLogPart4
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasurePrimePart2
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CardLt12
public import Proofs.ArtinGalois.CombinatoricsGraphNs618ArtinGaloisEqPart57
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure154
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticLePart12
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ArtinGaloisLePart3
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureMeasurablePart12
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasure534
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart38
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLePart3

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.WittSubspaceNs8 AnalyticZeroFree.ConvexMeasureNs1278

section IsMatrixLinearExistsPred78
variable {κ : ℕ} {ω : ConvexMeasureNs10} {g : CoreArithmeticNs2422} {Lp m h k Y : ℕ} {ℓ S G wd : ℝ} {r : ℕ → ℝ}
  {iA artinGaloisDef_970 : ℕ → ℕ} {σ : Type} [Fintype σ] [DecidableEq σ]

omit [DecidableEq σ] in
private theorem artin_galois_prop_of_prime_sum_lem_2 (h_le_hyp_14146 : ConvexMeasureNs680 κ ω g Lp m h k Y ℓ S G wd)
    (hT : ExpStruct32 g Lp m (2 ^ h) k wd r iA artinGaloisDef_970) (hE : IsExpSumIntegralLePred g Lp m h ℓ wd iA artinGaloisDef_970)
    (h_step_hyp_6698 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (P : Nat.Primes) :
    ∑ x : σ, Cone.finrankSubmoduleLogDef (P : ℕ) (2 * m)
        (convexMeasureDef_110 m (2 ^ h) k wd (r (h_step_hyp_6698 x).1) (convexMeasureDef_718 g Lp m ℓ wd)
          (convexMeasureDef_330 hT (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2 (h_step_hyp_6698 x).1.isLt) (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2)
        ((convexMeasureDef_330 hT (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2 (h_step_hyp_6698 x).1.isLt).IsSumLtPred4 (iA (h_step_hyp_6698 x).1)) ≤
      ((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2 := by
  have : Fact (P : ℕ).Prime := ⟨P.2⟩
  have key : ∀ x : σ, Cone.finrankSubmoduleLogDef (P : ℕ) (2 * m)
        (convexMeasureDef_110 m (2 ^ h) k wd (r (h_step_hyp_6698 x).1) (convexMeasureDef_718 g Lp m ℓ wd)
          (convexMeasureDef_330 hT (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2 (h_step_hyp_6698 x).1.isLt) (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2)
        ((convexMeasureDef_330 hT (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2 (h_step_hyp_6698 x).1.isLt).IsSumLtPred4 (iA (h_step_hyp_6698 x).1)) ≤
      ∑ d ∈ Finset.range (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
          ((convexMeasureDef_110 m (2 ^ h) k wd (r (h_step_hyp_6698 x).1) (convexMeasureDef_718 g Lp m ℓ wd)
            (convexMeasureDef_330 hT (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2 (h_step_hyp_6698 x).1.isLt) (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2 d μ : ℝ) -
            ((convexMeasureDef_330 hT (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2 (h_step_hyp_6698 x).1.isLt).IsSumLtPred4 (iA (h_step_hyp_6698 x).1) d μ : ℝ)) ^ 2 / μ := by
    intro x
    set α := (h_step_hyp_6698 x).1
    set a := (h_step_hyp_6698 x).2
    set t := convexMeasureDef_330 hT α a α.isLt
    have hst := convex_measure_prop_lem_1340 (ℓ := ℓ) hT α a
    refine sum_integral_le_of_measurable_prime_lem (P : ℕ) (2 * m) (lo := g.β)
      (hi := max (2 * ((m : ℝ) ^ 2 * wd)) (g.β * Real.exp (iA α * g.η))) (C := (iA α : ℝ) + 1)
      g.val_fld_5168 hst.1 ?_ ?_ ?_
    · intro d
      unfold TowerConstants.IsSumLtPred4
      refine Finset.measurable_sum _ fun i _ => ?_
      split_ifs
      · exact measurable_one.indicator measurableSet_Ioc
      · exact measurable_const
    · intro d μ
      constructor
      · have := convex_measure_le_lem_194 m (2 ^ h) k wd (r α) (convexMeasureDef_718 g Lp m ℓ wd) t α a d μ
        have h1 : ((convexMeasureDef_110 m (2 ^ h) k wd (r α) (convexMeasureDef_718 g Lp m ℓ wd) t α a d μ : ℝ)) ≤ 1 := by
          exact_mod_cast this
        have : (0 : ℝ) ≤ iA α := Nat.cast_nonneg _
        linarith
      · unfold TowerConstants.IsSumLtPred4
        push_cast
        calc (∑ i ∈ Finset.range (iA α), ((if d < t.card_le_lem_910 i then (g.absDef_114 i).indicator 1 μ else 0 : ℝ≥0) : ℝ))
            ≤ ∑ i ∈ Finset.range (iA α), (1 : ℝ) := by
              refine Finset.sum_le_sum fun i _ => ?_
              split_ifs
              · by_cases hμ : μ ∈ g.absDef_114 i
                · simp [Set.indicator_of_mem hμ]
                · simp [Set.indicator_of_notMem hμ]
              · simp
          _ = iA α := by simp
          _ ≤ iA α + 1 := by linarith
    · intro d μ coeff_ne_zero_of_val_lem
      rcases coeff_ne_zero_of_val_lem with coeff_ne_zero_of_val_lem | coeff_ne_zero_of_val_lem
      · have hb : ¬ (μ ≤ g.β ∨ 2 * ((m : ℝ) ^ 2 * wd) < μ) := fun hμ =>
          coeff_ne_zero_of_val_lem (convex_measure_eq_zero_lem_534 h_le_hyp_14146 hT hE α a d hμ)
        push Not at hb
        exact ⟨hb.1.le, le_max_of_le_left hb.2⟩
      · unfold TowerConstants.IsSumLtPred4 at coeff_ne_zero_of_val_lem
        obtain ⟨i, hi, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero coeff_ne_zero_of_val_lem
        have hi' : i < iA α := Finset.mem_range.mp hi
        split_ifs at hne' with hd
        · have hμ : μ ∈ g.absDef_114 i := by
            by_contra hμ
            exact hne' (Set.indicator_of_notMem hμ _)
          obtain ⟨h1, h2⟩ := hμ
          have e1 : g.β ≤ g.β * Real.exp (i * g.η) := by
            have : 1 ≤ Real.exp (i * g.η) := Real.one_le_exp (by positivity [g.val_fld_6058.le])
            nlinarith [g.val_fld_5168]
          have e2 : g.β * Real.exp ((i + 1) * g.η) ≤ g.β * Real.exp (iA α * g.η) := by
            have : ((i : ℝ) + 1) ≤ iA α := by exact_mod_cast hi'
            gcongr
            · exact g.val_fld_5168.le
            · exact g.val_fld_6058.le
          exact ⟨(e1.trans h1.le), le_max_of_le_right (h2.trans e2)⟩
        · exact absurd rfl hne'
  calc _ ≤ ∑ x : σ, ∑ d ∈ Finset.range (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
          ((convexMeasureDef_110 m (2 ^ h) k wd (r (h_step_hyp_6698 x).1) (convexMeasureDef_718 g Lp m ℓ wd)
            (convexMeasureDef_330 hT (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2 (h_step_hyp_6698 x).1.isLt) (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2 d μ : ℝ) -
            ((convexMeasureDef_330 hT (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2 (h_step_hyp_6698 x).1.isLt).IsSumLtPred4 (iA (h_step_hyp_6698 x).1) d μ : ℝ)) ^ 2 / μ :=
        Finset.sum_le_sum fun x _ => key x
    _ = ∑ y : Fin (2 ^ h) × Fin (2 ^ h), ∑ d ∈ Finset.range (2 * m), ∫ μ in Set.Ioi (0 : ℝ),
          ((convexMeasureDef_110 m (2 ^ h) k wd (r y.1) (convexMeasureDef_718 g Lp m ℓ wd)
            (convexMeasureDef_330 hT y.1 y.2 y.1.isLt) y.1 y.2 d μ : ℝ) -
            ((convexMeasureDef_330 hT y.1 y.2 y.1.isLt).IsSumLtPred4 (iA y.1) d μ : ℝ)) ^ 2 / μ :=
        Fintype.sum_equiv h_step_hyp_6698 _ _ fun x => rfl
    _ = _ := Fintype.sum_prod_type _
    _ ≤ _ := sum_integral_le_lem_6 h_le_hyp_14146 hT hE

private theorem artin_galois_le_lem_2276 (hT : ExpStruct32 g Lp m (2 ^ h) k wd r iA artinGaloisDef_970) (α a : Fin (2 ^ h)) :
    ConvexMeasureNs1910 (2 * m) (fun i μ => (absDef_2 (2 ^ h) a (logSumDef_16 m k wd (r α) μ i / logDef_4 (convexMeasureDef_534 m))).toNNReal) ∧
      ∀ i μ, ((absDef_2 (2 ^ h) a (logSumDef_16 m k wd (r α) μ i / logDef_4 (convexMeasureDef_534 m))).toNNReal : ℝ) ≤ 1 := by
  exact ⟨AnalyticZeroFree.ConvexMeasureNs1278.convex_measure_eq_lem_4270 hT α a, fun i μ => by exact_mod_cast AnalyticZeroFree.ConvexMeasureNs1278.convex_measure_le_lem_944 _ _ _⟩

private theorem artin_galois_le_lem_360 (hm : 1 ≤ m) (α : ℕ) :
    ConvexMeasureNs1910 (2 * m) (convexMeasureDef_644 fun ν => (absDef_2 (2 ^ h) α (convexMeasureDef_718 g Lp m ℓ wd ν)).toNNReal) ∧
      ∀ i μ, (convexMeasureDef_644 (fun ν => (absDef_2 (2 ^ h) α (convexMeasureDef_718 g Lp m ℓ wd ν)).toNNReal) i μ : ℝ) ≤ 1 := by
  exact ⟨AnalyticZeroFree.ConvexMeasureNs1278.convex_measure_prop_of_measurable_lem_106 (by omega) (AnalyticZeroFree.ConvexMeasureNs1278.measurable_eq_lem_122 g Lp m (2 ^ h) α ℓ wd)
    (fun μ => AnalyticZeroFree.ConvexMeasureNs1278.convex_measure_le_lem_944 _ _ _),
    fun i μ => AnalyticZeroFree.ConvexMeasureNs1278.convex_measure_le_lem_2898 (fun μ => AnalyticZeroFree.ConvexMeasureNs1278.convex_measure_le_lem_944 _ _ _) i μ⟩

private theorem artin_galois_le_lem_2228 (hT : ExpStruct32 g Lp m (2 ^ h) k wd r iA artinGaloisDef_970) (α a : Fin (2 ^ h)) :
    ConvexMeasureNs1910 (2 * m) ((convexMeasureDef_330 hT α a α.isLt).IsSumLtPred4 Lp) ∧
      ∀ i μ, (((convexMeasureDef_330 hT α a α.isLt).IsSumLtPred4 Lp i μ : ℝ≥0) : ℝ) ≤ 1 := by
  exact ⟨AnalyticZeroFree.ConvexMeasureNs1278.convex_measure_prop_lem_912 hT α a, fun i μ => by exact_mod_cast AnalyticZeroFree.ConvexMeasureNs1278.convex_measure_le_lem_3552 _ _ _ _⟩

end IsMatrixLinearExistsPred78

theorem artin_galois_le_of_galois_lem_10 (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (hL : IsLogExpPrimeExistsPred L) (hP : IsLogExpSqrtExistsPred L) (hR : IsLogSqrtExistsPred L) : ∃ κ : ℕ, 10 ≤ κ ∧
    ∀ (w : CombinatoricsGraphNs232 L) (ω : ConvexMeasureNs10) (β : L ≃ₐ[ℚ] L) (g : CoreArithmeticNs2422) (Lp m h k Y : ℕ) (ℓ S G wd : ℝ) (sc : CoreArithmeticNs3364)
      (iA artinGaloisDef_970 : ℕ → ℕ) (r : ℕ → ℝ) (hT : ExpStruct32 g Lp m (2 ^ h) k wd r iA artinGaloisDef_970)
      {σ : Type} [Fintype σ] [DecidableEq σ] (h_step_hyp_6698 : σ ≃ Fin (2 ^ h) × Fin (2 ^ h)) (q : ℕ) [NeZero q],
      w.ArtinGaloisNs2920 κ ω g Lp m h k Y ℓ S G wd → IsExpSumIntegralLePred g Lp m h ℓ wd iA artinGaloisDef_970 →
      sc.ω = ω → sc.n = 2 * m → sc.lo = Y → sc.Y ≤ 4 * Y → S ^ 3 ≤ sc.T → sc.τ ≤ tau_2 S → sc.e ≤ ((m : ℝ) ^ 30)⁻¹ →
      ConvexMeasureNs1712 κ ω m ℓ S wd (2 * m) q →
      ∀ J : ∀ x, w.ConvexMeasureNs1206 sc β q
          ((convexMeasureDef_330 hT (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2 (h_step_hyp_6698 x).1.isLt).IsSumLtPred4 (iA (h_step_hyp_6698 x).1)),
        w.CoreArithmeticNs3442 J (S ^ 3) (Fintype.card σ * m * (m * wd) * (200 * ℓ) ^ (κ + 3)) ((m : ℝ) ^ 2)⁻¹ := by
  obtain ⟨κ₁, hκ₁, H₁⟩ := AnalyticZeroFree.Field.Quantitative.prime_le_lem_20 L hR
  obtain ⟨κ₂, hκ₂, H₂⟩ := AnalyticZeroFree.Field.Quantitative.prime_le_of_galois_lem L hL
  obtain ⟨κ₃, h_le_hyp_7688, H₃⟩ := AnalyticZeroFree.Field.Quantitative.exp_prime_le_lem_2 L hP
  refine ⟨max κ₁ (max κ₂ κ₃), le_trans hκ₁ (le_max_left _ _), ?_⟩
  intro w ω β g Lp m h k Y ℓ S G wd sc iA artinGaloisDef_970 r hT σ _ _ h_step_hyp_6698 q _ h_le_hyp_14146 hE hω hn hlo hY val_fld_3972 hτ he hq J
  have h_le_hyp_2576 : κ₁ ≤ max κ₁ (max κ₂ κ₃) := le_max_left _ _
  have h_step_hyp_44066 : κ₂ ≤ max κ₁ (max κ₂ κ₃) := le_trans (le_max_left _ _) (le_max_right _ _)
  have h_step_hyp_32334 : κ₃ ≤ max κ₁ (max κ₂ κ₃) := le_trans (le_max_right _ _) (le_max_right _ _)
  set κ := max κ₁ (max κ₂ κ₃) with h_step_hyp_31482
  subst hω
  have h_eq_hyp_5616 := h_le_hyp_14146.1
  have hS : (100 : ℝ) ≤ S := h_eq_hyp_5616.artin_galois_eq_lem_2404.1
  have hm1 : (1 : ℝ) ≤ m := le_trans (by norm_num) h_eq_hyp_5616.m_ge
  have h_le_hyp_13276 : (1 : ℝ) ≤ 200 * ℓ := by linarith [h_eq_hyp_5616.prop_fld_920]
  have h_eq_hyp_7906 : 0 < wd := lt_of_lt_of_le (by positivity) (AnalyticZeroFree.ConvexMeasureNs1278.core_arithmetic_le_lem_6372 h_eq_hyp_5616)
  have h_ne_zero_hyp_1368 : (0 : ℝ) < 2 ^ h := by positivity
  have h_step_hyp_57742 := AnalyticZeroFree.Field.Quantitative.ConvexMeasureNs1278.artin_galois_prop_of_prime_lem_2 (w := w) h_le_hyp_14146 hT h_step_hyp_6698 hq (fun α => AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs74.mono'
    (H₁ w sc.ω β g Lp m h k Y q ℓ S G wd (r α) (h_le_hyp_14146.mono hκ₁ h_le_hyp_2576)
      ⟨by linarith [(hT.submodule_exists_lem_2 α α.isLt).1], (hT.submodule_exists_lem_2 α α.isLt).2⟩ (AnalyticZeroFree.ConvexMeasureNs1278.core_arithmetic_prop_lem_1334 h_eq_hyp_5616 h_le_hyp_2576 hq))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_le_hyp_13276 h_le_hyp_2576) (by positivity)) le_rfl)
  have polynomial_rings_le_of_mvpoly_poly_lem_152 := AnalyticZeroFree.Field.Quantitative.ConvexMeasureNs1278.prime_prop_lem_42 (w := w) h_le_hyp_14146 hT h_step_hyp_6698 hq (fun x => H₂ w sc.ω β g Lp m h k Y q ℓ S G wd
    (convexMeasureDef_330 hT (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2 (h_step_hyp_6698 x).1.isLt) (h_le_hyp_14146.mono hκ₂ h_step_hyp_44066)
    (by rw [convex_measure_eq_lem_5272 hT]; exact convex_measure_le_lem_328 hT _ (h_step_hyp_6698 x).2.isLt) (AnalyticZeroFree.ConvexMeasureNs1278.core_arithmetic_prop_lem_1334 h_eq_hyp_5616 h_step_hyp_44066 hq))
  have hlo := AnalyticZeroFree.Field.Quantitative.ConvexMeasureNs1278.convex_measure_prop_of_exp_lem_2 (w := w) h_le_hyp_14146 hE h_step_hyp_6698 hq h_le_hyp_7688 h_step_hyp_32334
    (fun j₁ j₂ h1 h2 h3 h4 h5 => H₃ w sc.ω β g Lp m h k Y q ℓ S G wd j₁ j₂ h1 h2 h3 h4 h5)
  have hcard : (Fintype.card σ : ℝ) = ((2 : ℝ) ^ h) ^ 2 := by
    rw [Fintype.card_congr h_step_hyp_6698, Fintype.card_prod, Fintype.card_fin]; push_cast; ring
  have h_eq_hyp_5914 := h_le_hyp_14146.artin_galois_le_of_card_lem_28 hq h_le_hyp_14146.combinatorics_graph_le_lem_22 σ
  have h_log_height_hyp_40 : 2 * (Fintype.card σ : ℝ) ≤ S := by
    rw [hcard]
    have h1 := h_eq_hyp_5616.core_arithmetic_le_lem_2526
    have h2 : (2 : ℝ) ^ h * 2 ^ h ≤ (2 * (m : ℝ) ^ 6) * (2 * (m : ℝ) ^ 6) := mul_le_mul h1 h1 h_ne_zero_hyp_1368.le (by positivity)
    have h3 : (m : ℝ) ^ 13 ≤ (m : ℝ) ^ (40 * κ) := pow_le_pow_right₀ hm1 (by omega)
    have h4 : 8 * (m : ℝ) ^ 12 ≤ (m : ℝ) ^ 13 := by
      have : (8 : ℝ) ≤ m := by linarith [h_eq_hyp_5616.m_ge]
      calc 8 * (m : ℝ) ^ 12 ≤ m * (m : ℝ) ^ 12 := mul_le_mul_of_nonneg_right this (by positivity)
        _ = (m : ℝ) ^ 13 := by ring
    nlinarith [h_eq_hyp_5616.prop_fld_1016]
  have h_le_hyp_4530 : 1 ≤ m := by exact_mod_cast hm1
  obtain ⟨h_step_hyp_18880, h_nat_deg_eq_hyp_30, h_mem_hyp_2286⟩ := AnalyticZeroFree.ConvexMeasureNs1278.core_arithmetic_le_lem_140 h_eq_hyp_5616
  obtain ⟨he₁, h_le_hyp_8948, h_step_hyp_40494, matrix_linear_eq_zero_lem_1192, hfin⟩ := AnalyticZeroFree.ConvexMeasureNs1278.core_arithmetic_le_lem_2934 h_eq_hyp_5616 sc.polynomial_rings_lt_lem_40.le he
  have h_le_hyp_13632 := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs74.convex_measure_prop_of_prime_card_lem h_le_hyp_14146.artin_galois_eq_lem_2404 h_eq_hyp_5914.1 h_log_height_hyp_40 (fun P hP _ => h_eq_hyp_5914.2 P hP)
    (by
      intro i hi P _ x
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with rfl | rfl | rfl
      · exact (artin_galois_le_lem_2276 hT (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2).1
      · exact (artin_galois_le_lem_360 h_le_hyp_4530 _).1
      · exact (artin_galois_le_lem_2228 hT (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2).1)
    (by
      intro P x i μ
      simp only [Pi.add_apply, NNReal.coe_add]
      linarith [(artin_galois_le_lem_2276 hT (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2).2 i μ, (artin_galois_le_lem_360 (g := g) (Lp := Lp) (ℓ := ℓ) (wd := wd) (h := h) h_le_hyp_4530
        (2 ^ h - 1 - ((h_step_hyp_6698 x).1 : ℕ))).2 i μ, (artin_galois_le_lem_2228 hT (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2).2 i μ])
    (by rw [hcard] at *; linarith) (by positivity) (by positivity) (by positivity) he₁ he₁ (by rw [hcard]; exact h_le_hyp_8948)
    (by rw [hcard]; linarith) h_step_hyp_57742 hlo polynomial_rings_le_of_mvpoly_poly_lem_152
  rw [hcard] at h_le_hyp_13632
  have h_eq_hyp_9548 := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs74.mono' h_le_hyp_13632 h_nat_deg_eq_hyp_30 le_rfl
  have hA : 0 < 2 ^ h := Nat.two_pow_pos h
  have : Nonempty σ := ⟨h_step_hyp_6698.symm (⟨0, hA⟩, ⟨0, hA⟩)⟩
  intro X hX
  rw [← hn] at h_eq_hyp_9548
  have hN : 10 * (Fintype.card σ : ℝ) ≤ sc.T := by
    have h5 : 5 * S ≤ S ^ 3 := by
      have : (5 : ℝ) ≤ S ^ 2 := by nlinarith
      calc 5 * S ≤ S ^ 2 * S := mul_le_mul_of_nonneg_right this (by linarith)
        _ = S ^ 3 := by ring
    linarith
  have hST : S ≤ sc.T := le_trans (le_self_pow₀ (by linarith) (by norm_num)) val_fld_3972
  have hap := AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.convex_measure_prop_of_log_prime_lem_8 w (sc := sc) h_eq_hyp_9548 J
    (fun P _ x => by rw [hn]; exact convex_measure_prop_lem_1340 hT (h_step_hyp_6698 x).1 (h_step_hyp_6698 x).2)
    (fun P x i μ => convex_measure_le_lem_194 _ _ _ _ _ _ _ _ _ _ _)
    (Real.sqrt_nonneg (((2 : ℝ) ^ h) ^ 2 * ((m : ℝ) ^ 4)⁻¹ / 2))
    (fun P _ => by
      rw [Real.sq_sqrt (by positivity), hn]
      exact artin_galois_prop_of_prime_sum_lem_2 h_eq_hyp_5616 hT hE h_step_hyp_6698 P)
    (z := 2 * m * ℓ) (fun P hP => by
      rw [hn]; push_cast
      have := h_eq_hyp_5616.log_le_fld_20 P hP
      have h_le_hyp_4158 : (0 : ℝ) ≤ 2 * m := by positivity
      calc 2 * (m : ℝ) * Real.log P ≤ 2 * m * ℓ := mul_le_mul_of_nonneg_left this h_le_hyp_4158)
    hτ (by linarith) (le_trans val_fld_3972 sc.polynomial_rings_le_lem_1844) h_mem_hyp_2286 matrix_linear_eq_zero_lem_1192 hN (le_trans (AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs2052.artin_galois_le_lem_1856 w h_le_hyp_14146.artin_galois_eq_lem_2404) hST) X hX
  rw [hcard]
  refine AnalyticZeroFree.Field.Quantitative.CombinatoricsGraphNs232.ConvexMeasureNs14.mono w hap le_rfl le_rfl ?_
  rw [Real.sq_sqrt (by positivity), hcard]
  calc Real.sqrt _ ≤ Real.sqrt ((((m : ℝ) ^ 2)⁻¹) ^ 2 * ((2 : ℝ) ^ h) ^ 2) := Real.sqrt_le_sqrt (by linarith [hfin])
    _ = ((m : ℝ) ^ 2)⁻¹ * Real.sqrt (((2 : ℝ) ^ h) ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]

end AnalyticZeroFree.Field.Quantitative
