module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleLogLePrime
public import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLePart2

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CombinatoricsGraphNs786
open CoreArithmeticNs3666

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {y z : A.M.F}

theorem convex_measure_exists_lem_386 (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) {r : ℝ} (hy : y.ConvexMeasureNs78 r) (t : ℝ≥0) :
    ∃ y', A.ConvexMeasureReductionNs2 y' ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ d.D y' ≤ t * d.D y ∧
      dist y' (t • y) ≤ 2 := by
  obtain ⟨θ, hθ, hD⟩ := d.convex_measure_exists_lem_156 (polynomial_rings_eq_lem_7266.smul t) one_pos
  set w := (t • y).convex_measure_prop_lem 1 θ one_pos
  refine ⟨w.convex_measure_eq_lem_126 (-θ), ((polynomial_rings_eq_lem_7266.smul t).convex_measure_prop_lem θ one_pos).convex_measure_eq_lem_126 _,
    CoreArithmeticNs1618.convex_measure_prop_lem_1732 (hy.smul t) hθ, ?_, ?_⟩
  · rw [CoreArithmeticNs1618.convex_measure_exists_lem_334, ← d.convex_measure_eq_lem_1554 t 0 y, FilteredRingGrading.convex_measure_eq_lem_2798]
    exact hD
  · have hm := CoreArithmeticNs1618.convex_measure_eq_lem_1214 A
    have e₁ : dist (w.convex_measure_eq_lem_126 (-θ)) w ≤ 1 := by
      rw [FilteredRingGrading.sqrt_abs_le_lem_10 hm, abs_neg, abs_of_nonneg hθ.1]
      exact hθ.2.le
    have e₂ : dist w (t • y) ≤ 1 := by
      simpa [hm, dist_comm] using FilteredRingGrading.convex_measure_le_lem_3330 (θ := θ) one_pos (t • y)
    linarith [dist_triangle (w.convex_measure_eq_lem_126 (-θ)) w (t • y)]

theorem log_sum_le_of_prime_lem_20 {C : ℝ} (hA : d.IsLogLePred30 C) {r : ℕ} (hr : 1 ≤ r) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y)
    (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z) (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y r) (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z r) (T : Finset Nat.Primes) :
    d.D (y ⊞₂ z) + ∑ P ∈ T, A.suppSumDef P y z * Real.log P ≤
      d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have my := convex_measure_iff_lem_166.2 hy
  have witt_subspace_eq_lem_2366 := convex_measure_iff_lem_166.2 hz
  have box := hA.box y z 1 r one_pos hr' polynomial_rings_eq_lem_7266 abelianHeightsDef_16 my witt_subspace_eq_lem_2366
  have part := (d.log_prime_eq_lem_8 one_pos polynomial_rings_eq_lem_7266 abelianHeightsDef_16 my witt_subspace_eq_lem_2366).sum_le_tsum T fun P _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (MatrixLinearNs110.matrix_linear_le_lem_1636 P y z)
  have diff_on_diff_exists_lem_8 : Real.log (2 * r / 1) ≤ 2 * r := by
    rw [div_one]
    exact (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hC := mul_le_mul_of_nonneg_left diff_on_diff_exists_lem_8 (mul_nonneg hA.nonneg (by linarith : (0 : ℝ) ≤ r))
  simp only [ConvexMeasureNs62.logPrimeSumDef_4] at box
  simp only [mul_comm (A.suppSumDef _ y z)]
  linarith

variable {ι : Type} (y : ι → A.M.F)

structure ConvexMeasureNs1172 (C : ℝ) (ρ : ℕ) (s : Finset ι) (Y : A.M.F) (err : Nat.Primes → ℝ) : Prop where
  fin : A.ConvexMeasureReductionNs2 Y
  mean : Y.integrable_integral_eq_of_tendsto_lem = ∑ l ∈ s, (y l).integrable_integral_eq_of_tendsto_lem
  convex_measure_le_lem_1566 : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes,
    d.D Y + ∑ P ∈ T, err P * Real.log P ≤
      ∑ l ∈ s, d.D (y l) + s.card * (2 * C * (ρ : ℝ) ^ 2)
  red : ∀ (P : Nat.Primes) {W : Type} [AddCommMonoid W] (f : W → (A.res P).M.F) (a : ι → W),
    f 0 = 0 →
    (∀ u v, f (u + v) = f u ⊞₂ f v) →
    dist (A.primeDef_126 P Y) (f (∑ l ∈ s, a l)) ≤
      ∑ l ∈ s, dist (A.primeDef_126 P (y l)) (f (a l)) + s.card * √(8 * ρ * err P)

theorem card_exists_lem_64 {C : ℝ} (hA : d.IsLogLePred30 C) {r ρ : ℕ} (hρ : 1 ≤ ρ)
    (fin : ∀ l, A.ConvexMeasureReductionNs2 (y l)) (convexMeasureDef_462 : ∀ l, ConvexMeasureNs2026.ConvexMeasureNs836 (y l) r) (s : Finset ι)
    (hs : s.card * r ≤ ρ) :
    ∃ Y err, ConvexMeasureNs2026.ConvexMeasureNs836 Y (s.card * r) ∧ ConvexMeasureNs1172 d y C ρ s Y err := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, 0, by simpa using ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20,
      ⟨MatrixLinearNs110.ConvexMeasureReductionNs2.mvpoly_poly_eq_lem_20, by simp [FilteredRingGrading.convex_measure_eq_zero_lem_854], fun _ => le_rfl, fun T => by simp [d.witt_subspace_eq_lem_1384], ?_⟩⟩
    intro P W _ f a h0 _
    have h : A.primeDef_126 P 0 = 0 := FilteredRingGrading.convex_measure_eq_zero_lem_252 _ _ _
    simp [h, h0]
  | @insert l s hl ih =>
    rw [Finset.card_insert_of_notMem hl] at hs ⊢
    have hs' : s.card * r ≤ ρ := le_trans (Nat.mul_le_mul_right _ (Nat.le_succ _)) hs
    obtain ⟨Y, err, val_fld_2586, hY⟩ := ih hs'
    have ly : ConvexMeasureNs2026.ConvexMeasureNs836 (y l) ρ := (convexMeasureDef_462 l).mono (le_trans (by nlinarith) hs)
    have h_step_hyp_24190 : ConvexMeasureNs2026.ConvexMeasureNs836 Y ρ := val_fld_2586.mono hs'
    refine ⟨y l ⊞₂ Y, fun P => A.suppSumDef P (y l) Y + err P, ?_,
      ⟨(fin l).box hY.fin, ?_, fun P => add_nonneg (MatrixLinearNs110.matrix_linear_le_lem_1636 P _ _) (hY.convex_measure_le_lem_1566 P),
        ?_, ?_⟩⟩
    · simpa [add_mul, add_comm] using (convexMeasureDef_462 l).box val_fld_2586
    · rw [FilteredRingGrading.convex_measure_eq_lem_1062, hY.mean, Finset.sum_insert hl]
    · intro T
      have k := log_sum_le_of_prime_lem_20 d hA hρ (fin l) hY.fin ly h_step_hyp_24190 T
      have h := hY.height T
      rw [Finset.sum_insert hl, Finset.card_insert_of_notMem hl]
      push_cast
      simp only [add_mul, one_mul, Finset.sum_add_distrib]
      linarith
    · intro P W _ f a h0 hf
      simp only [Finset.sum_insert hl, Finset.card_insert_of_notMem hl]
      rw [hf]
      have c0 := MatrixLinearNs110.matrix_linear_le_lem_1636 P (y l) Y
      have e0 := hY.convex_measure_le_lem_1566 P
      have s1 := Real.abs_le_sqrt ((d.convex_measure_le_of_prime_lem_20 one_pos (fin l) hY.fin (convex_measure_iff_lem_166.2 ly)
        (convex_measure_iff_lem_166.2 h_step_hyp_24190) P).1.trans
          (mul_le_mul_of_nonneg_left (by linarith) (by positivity) :
            _ ≤ 8 * (ρ : ℝ) * (A.suppSumDef P (y l) Y + err P)))
      have s2 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (by linarith) (by positivity) :
        8 * (ρ : ℝ) * err P ≤ 8 * ρ * (A.suppSumDef P (y l) Y + err P))
      rw [abs_of_nonneg dist_nonneg] at s1
      have := mul_le_mul_of_nonneg_left s2 s.card.cast_nonneg
      push_cast
      linarith [hY.red P f a h0 hf,
        convex_measure_eq_lem_7224 (A.primeDef_126 P (y l)) (A.primeDef_126 P Y) (f (a l)) (f (∑ l ∈ s, a l)),
        dist_triangle (A.primeDef_126 P (y l ⊞₂ Y)) (A.primeDef_126 P (y l) ⊞₂ A.primeDef_126 P Y)
          (f (a l) ⊞₂ f (∑ l ∈ s, a l))]
end PlacedTensorLiouville.Heights.CombinatoricsGraphNs786
