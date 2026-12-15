module

public import Proofs.ConvexMeasure.PlacedTensorLiouvilleIntegrableLe16
public import Proofs.ConvexMeasure.CoreArithmeticNs1618LatticeConvexMeasureLe

@[expose] public section

open scoped NNReal BigOperators
noncomputable section

namespace PlacedTensorLiouville.Heights.CombinatoricsGraphNs786
open CoreArithmeticNs3666

variable {A : MatrixLinearNs110} (d : ConvexMeasureNs62 A) {y z : A.M.F}

theorem convex_measure_exists_lem_386 (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) {r : ℝ} (hy : y.ConvexMeasureNs78 r) (t : ℝ≥0) :
    ∃ y', A.ConvexMeasureReductionNs2 y' ∧ ConvexMeasureNs2026.ConvexMeasureNs836 y' (⌈(t : ℝ) * r⌉₊ + 1) ∧ d.D y' ≤ t * d.D y ∧ dist y' (t • y) ≤ 2 := by
  obtain ⟨θ, hθ, hD⟩ := d.convex_measure_exists_lem_156 (polynomial_rings_eq_lem_7266.smul t) one_pos
  refine ⟨((t • y).convex_measure_prop_lem 1 θ one_pos).convex_measure_eq_lem_126 (-θ), ((polynomial_rings_eq_lem_7266.smul t).convex_measure_prop_lem θ one_pos).convex_measure_eq_lem_126 _,
    CoreArithmeticNs1618.convex_measure_prop_lem_1732 (hy.smul t) hθ, ?_, ?_⟩
  · rw [CoreArithmeticNs1618.convex_measure_exists_lem_334, ← d.convex_measure_eq_lem_1554 t 0 y, FilteredRingGrading.convex_measure_eq_lem_2798]
    exact hD
  · have shift := FilteredRingGrading.sqrt_abs_le_lem_10 (CoreArithmeticNs1618.convex_measure_eq_lem_1214 A) ((t • y).convex_measure_prop_lem 1 θ one_pos) (-θ)
    have round := FilteredRingGrading.convex_measure_le_lem_3330 (θ := θ) one_pos (t • y)
    rw [CoreArithmeticNs1618.convex_measure_eq_lem_1214, Real.sqrt_one, dist_comm] at round
    rw [abs_neg, abs_of_nonneg hθ.1] at shift
    linarith [dist_triangle (((t • y).convex_measure_prop_lem 1 θ one_pos).convex_measure_eq_lem_126 (-θ)) ((t • y).convex_measure_prop_lem 1 θ one_pos) (t • y), hθ.2]

theorem log_sum_le_of_prime_lem_20 {C : ℝ} (hA : d.IsLogLePred30 C) {r : ℕ} (hr : 1 ≤ r) (polynomial_rings_eq_lem_7266 : A.ConvexMeasureReductionNs2 y) (abelianHeightsDef_16 : A.ConvexMeasureReductionNs2 z)
    (hy : ConvexMeasureNs2026.ConvexMeasureNs836 y r) (hz : ConvexMeasureNs2026.ConvexMeasureNs836 z r) (T : Finset Nat.Primes) :
    d.D (y ⊞₂ z) + ∑ P ∈ T, A.suppSumDef P y z * Real.log P ≤ d.D y + d.D z + 2 * C * (r : ℝ) ^ 2 := by
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have my := convex_measure_iff_lem_166.2 hy
  have witt_subspace_eq_lem_2366 := convex_measure_iff_lem_166.2 hz
  have box := hA.box y z 1 r one_pos hr' polynomial_rings_eq_lem_7266 abelianHeightsDef_16 my witt_subspace_eq_lem_2366
  have part := (d.log_prime_eq_lem_8 one_pos polynomial_rings_eq_lem_7266 abelianHeightsDef_16 my witt_subspace_eq_lem_2366).sum_le_tsum T fun ℓ _ =>
    mul_nonneg (Real.log_natCast_nonneg _) (MatrixLinearNs110.matrix_linear_le_lem_1636 ℓ y z)
  have log : Real.log (2 * r) ≤ 2 * r := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have matrix_linear_le_lem_536 := mul_le_mul_of_nonneg_left log (mul_nonneg hA.nonneg (by linarith : (0 : ℝ) ≤ r))
  simp only [ConvexMeasureNs62.logPrimeSumDef_4, div_one] at box
  simp only [mul_comm (A.suppSumDef _ y z)]
  linarith

variable {ι : Type} (y : ι → A.M.F)

structure ConvexMeasureNs1172 (C : ℝ) (ρ : ℕ) (s : Finset ι) (Y : A.M.F) (err : Nat.Primes → ℝ) : Prop where
  fin : A.ConvexMeasureReductionNs2 Y
  mean : Y.integrable_integral_eq_of_tendsto_lem = ∑ l ∈ s, (y l).integrable_integral_eq_of_tendsto_lem
  convex_measure_le_lem_1566 : ∀ P, 0 ≤ err P
  height : ∀ T : Finset Nat.Primes,
    d.D Y + ∑ P ∈ T, err P * Real.log P ≤ ∑ l ∈ s, d.D (y l) + s.card * (2 * C * (ρ : ℝ) ^ 2)
  red : ∀ (P : Nat.Primes) {W : Type} [AddCommMonoid W] (f : W → (A.res P).M.F) (a : ι → W), f 0 = 0 →
    (∀ u v, f (u + v) = f u ⊞₂ f v) →
    dist (A.primeDef_126 P Y) (f (∑ l ∈ s, a l)) ≤ ∑ l ∈ s, dist (A.primeDef_126 P (y l)) (f (a l)) + s.card * √(8 * ρ * err P)

theorem card_exists_lem_64 {C : ℝ} (hA : d.IsLogLePred30 C) {r ρ : ℕ} (hρ : 1 ≤ ρ) (fin : ∀ l, A.ConvexMeasureReductionNs2 (y l))
    (convexMeasureDef_462 : ∀ l, ConvexMeasureNs2026.ConvexMeasureNs836 (y l) r) (s : Finset ι) (hs : s.card * r ≤ ρ) :
    ∃ Y err, ConvexMeasureNs2026.ConvexMeasureNs836 Y (s.card * r) ∧ ConvexMeasureNs1172 d y C ρ s Y err := by
  induction s using Finset.cons_induction with
  | empty =>
    refine ⟨0, 0, ConvexMeasureNs2026.ConvexMeasureNs836.mvpoly_poly_eq_lem_20.core_arithmetic_le_lem_78 (Nat.zero_le _), .mvpoly_poly_eq_lem_20, by simp [FilteredRingGrading.convex_measure_eq_zero_lem_854], fun _ => le_rfl,
      fun T => by simp [d.witt_subspace_eq_lem_1384], fun P W _ f a f₀ _ => ?_⟩
    have : A.primeDef_126 P 0 = 0 := by simpa using MatrixLinearNs110.convex_measure_eq_lem_6320 P 0 (0 : A.M.F)
    simp [this, f₀]
  | cons l s hl ih =>
    rw [Finset.card_cons, add_one_mul] at hs
    obtain ⟨Y, err, primeZmodDef_6, h⟩ := ih (by omega)
    have h_step_hyp_20912 : ConvexMeasureNs2026.ConvexMeasureNs836 (y l) ρ := (convexMeasureDef_462 l).core_arithmetic_le_lem_78 (by omega)
    have h_step_hyp_28948 : ConvexMeasureNs2026.ConvexMeasureNs836 Y ρ := primeZmodDef_6.core_arithmetic_le_lem_78 (by omega)
    have col := fun P => MatrixLinearNs110.matrix_linear_le_lem_1636 P (y l) Y
    refine ⟨y l ⊞₂ Y, fun P => A.suppSumDef P (y l) Y + err P, ((convexMeasureDef_462 l).convex_measure_eq_lem_6082 primeZmodDef_6).core_arithmetic_le_lem_78 ?_, (fin l).box h.fin, ?_,
      fun P => add_nonneg (col P) (h.convex_measure_le_lem_1566 P), fun T => ?_, fun P W _ f a f₀ add => ?_⟩
    · rw [Finset.card_cons, add_one_mul, add_comm]
    · rw [FilteredRingGrading.convex_measure_eq_lem_1062, h.mean, Finset.sum_cons]
    · have step := log_sum_le_of_prime_lem_20 d hA hρ (fin l) h.fin h_step_hyp_20912 h_step_hyp_28948 T
      simp only [add_mul, Finset.sum_add_distrib, Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one]
      linarith [h.height T]
    · have step := (d.convex_measure_le_of_prime_lem_20 one_pos (fin l) h.fin (convex_measure_iff_lem_166.2 h_step_hyp_20912) (convex_measure_iff_lem_166.2 h_step_hyp_28948) P).1
      have mono : ∀ {e : ℝ}, e ≤ A.suppSumDef P (y l) Y + err P → √(8 * ρ * e) ≤ √(8 * ρ * (A.suppSumDef P (y l) Y + err P)) :=
        fun he => Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left he (by positivity))
      have new := (Real.le_sqrt_of_sq_le step).trans (mono (le_add_of_nonneg_right (h.convex_measure_le_lem_1566 P)))
      have core_arithmetic_eq_lem_15082 := mul_le_mul_of_nonneg_left (mono (le_add_of_nonneg_left (col P))) (Nat.cast_nonneg (α := ℝ) s.card)
      have both := convex_measure_eq_lem_7224 (A.primeDef_126 P (y l)) (A.primeDef_126 P Y) (f (a l)) (f (∑ l ∈ s, a l))
      have det_eq_lem_342 := dist_triangle (A.primeDef_126 P (y l ⊞₂ Y)) (A.primeDef_126 P (y l) ⊞₂ A.primeDef_126 P Y) (f (a l) ⊞₂ f (∑ l ∈ s, a l))
      simp only [Finset.sum_cons, Finset.card_cons, Nat.cast_add, Nat.cast_one, add]
      linarith [h.red P f a f₀ add]

end PlacedTensorLiouville.Heights.CombinatoricsGraphNs786
