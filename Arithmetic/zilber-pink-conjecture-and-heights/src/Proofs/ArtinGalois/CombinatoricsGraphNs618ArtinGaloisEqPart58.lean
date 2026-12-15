module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618FamilyConvexMeasureNs2052
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEq
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureEqPart10
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618LogSqrtLe
public import Proofs.ConvexMeasure.CombinatoricsGraphNs618ConvexMeasureLe
import Proofs.CoreArithmetic.CombinatoricsGraphNs618PrimeSumLe
import Proofs.ConvexMeasure.CombinatoricsGraphNs618IntegrableLe2
import Proofs.CoreArithmetic.CoreArithmeticNs2216ConvexMeasureLt
import Proofs.ConvexMeasure.MatrixLinearNs370DataInj48
import Proofs.CoreArithmetic.CoreArithmeticNs24ConeCoreArithmeticEqPart2
import Proofs.ConvexMeasure.ConvexMeasureNs506ConvexMeasureLePart3
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureMemPart5
import Proofs.ConvexMeasure.PlacedTensorLiouvilleConvexMeasureLePart64

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators NumberField
noncomputable section
namespace AnalyticZeroFree.Field.Quantitative
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
variable {σ : Type} [Fintype σ] [DecidableEq σ]

private theorem artin_galois_eq_of_prime_lem_50 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (y : w.W.M.F) :
    w.zmodZmodDef P y = (w.res (w.convexMeasureDef_482 P hP)).primeDef_126 y := by
  unfold CombinatoricsGraphNs232.zmodZmodDef
  rw [dif_pos hP]
  rfl

private theorem artin_galois_eq_of_prime_lem_4 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (A : ℝ≥0) (y : w.W.M.F) :
    w.zmodZmodDef P (y.convex_measure_le_lem_8 A) = (w.zmodZmodDef P y).convex_measure_le_lem_8 A := by
  rw [artin_galois_eq_of_prime_lem_50 w hP, artin_galois_eq_of_prime_lem_50 w hP]
  exact CoreArithmeticNs2216.convex_measure_lt_lem_308 _ A y

private theorem artin_galois_eq_of_prime_lem_76 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (y : w.W.M.F) :
    w.zmodZmodDef P y.matrix_linear_eq_lem_3254 = (w.zmodZmodDef P y).matrix_linear_eq_lem_3254 := by
  rw [artin_galois_eq_of_prime_lem_50 w hP, artin_galois_eq_of_prime_lem_50 w hP]
  exact CoreArithmeticNs2216.core_arithmetic_eq_zero_lem_838 _ y

private theorem artin_galois_eq_of_prime_lem_48 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} (hP : P ∈ w.IsMultiplicativeSpectrumPoint) (y : w.W.M.F) :
    (w.zmodZmodDef P y).integrable_integral_eq_of_tendsto_lem = y.integrable_integral_eq_of_tendsto_lem ∧ norm_integral_eq_of_measurable_lem (w.zmodZmodDef P y) = norm_integral_eq_of_measurable_lem y := by
  rw [artin_galois_eq_of_prime_lem_50 w hP]
  exact ConvexMeasureReductionNs.convex_measure_eq_lem_1674 w.toConvexMeasureReductionNs (w.convexMeasureDef_482 P hP) y

theorem convex_measure_ne_of_zmod_lem_10 (w : CombinatoricsGraphNs232 L) {P : Nat.Primes} {n : ℕ} {τ₁ τ₂ : ℝ} {E E' : σ → towerBound → ZMod ((P : ℕ) ^ n)}
    {V : σ → towerBound → 𝓞 L} (hE : w.CombinatoricsGraphNs150 P n τ₁ E V) (h_exp_le_hyp_114 : w.CombinatoricsGraphNs150 P n τ₂ E' V) (α : σ) :
    card_abs_prod_le_lem (fun o => E α o ≠ E' α o) ≤ τ₁ + τ₂ := by
  have h := ConvexMeasureNs506.convex_measure_ne_lem_36 (hE.2 α) (h_exp_le_hyp_114.2 α)
  refine le_trans (ConvexMeasureNs506.convex_measure_iff_lem_124 fun o ho => ?_) h
  by_contra hc
  push_neg at hc
  exact ho (hc.1.trans hc.2.symm)

theorem CombinatoricsGraphNs232.convex_measure_prop_of_prime_zmod_lem_30 (w : CombinatoricsGraphNs232 L) {ω : ConvexMeasureNs10} {S G : ℝ} (hreg : w.ConvexMeasureNs2052 ω S G) {n : ℕ}
    {a : Nat.Primes → σ → ℕ → ℝ → ℝ≥0} {V : σ → towerBound → 𝓞 L} (ht : w.ArtinGaloisNs2378 ω S n a V) {y : w.W.M.F} {R B : ℝ}
    (hy : w.IsRat y R B) {ν : ℝ} (hν : 1 ≤ ν) (h_step_hyp_31568 : ν ≤ S ^ 2)
    (h_step_hyp_16176 : ∀ P ∈ ω.S, ∀ E : σ → towerBound → ZMod ((P : ℕ) ^ n), (MatrixLinearNs1134 fun o α => E α o) →
      norm_integral_eq_of_measurable_lem (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E) ≤ ν)
    (E : (P : Nat.Primes) → σ → towerBound → ZMod ((P : ℕ) ^ n)) (hE : ∀ P ∈ ω.S, w.CombinatoricsGraphNs150 P n (4 * tau_2 S) (E P) V)
    {g : Nat.Primes → ℝ} (hg : ∀ P, 0 ≤ g P) {e : ℝ} (he : e ≤ S + 1) (IsSumExistsPred28 : ∑ P ∈ ω.S, ω.w P * g P ≤ e)
    (h_eq_hyp_3334 : ω.ConvexMeasureNs2124 (S⁻¹ ^ 9) fun P => dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2) :
    w.ArtinGaloisNs110 ω S n a V (20 * ν * Real.sqrt (1 + Real.log (ν * S)) + (e * (1 + 1 / S) + 1 / S)) B (e + 1 / S) := by
  classical
  obtain ⟨⟨hS, -, -, -⟩, hIn, -⟩ := hreg
  have hS0 : 0 < S := by linarith
  obtain ⟨-, hcard, htP⟩ := ht
  have h7 : ∀ P ∈ ω.S, 7 ≤ (P : ℕ) := ω.prop_fld_2172
  have h_ne_zero_hyp_1368 : 0 ≤ 20 * ν * Real.sqrt (1 + Real.log (ν * S)) := by positivity
  have h_eq_hyp_76 : 20 * ν * Real.sqrt (1 + Real.log (ν * S)) ≤ S ^ 3 - 2 * S ^ 2 := log_sqrt_le_lem_54 hS hν h_step_hyp_31568
  have htail : ∀ P ∈ ω.S, ∀ E' : σ → towerBound → ZMod ((P : ℕ) ^ n), (MatrixLinearNs1134 fun o α => E' α o) →
      dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E') ((w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E').convex_measure_le_lem_8 (20 * ν * Real.sqrt (1 + Real.log (ν * S))).toNNReal) ≤
        1 / (3 * S) := fun P hP E' h_exp_le_hyp_114 =>
    log_sqrt_le_lem (fun k => w.combinatoricsGraphDef_32.integrable_integral_le_of_zmod_lem P (h7 P hP) (htP P hP).1 h_exp_le_hyp_114 k) hS hν h_step_hyp_31568 (h_step_hyp_16176 P hP E' h_exp_le_hyp_114)
  generalize h_step_hyp_60346 : 20 * ν * Real.sqrt (1 + Real.log (ν * S)) = A at h_ne_zero_hyp_1368 h_eq_hyp_76 htail ⊢
  have ha0 : ((A.toNNReal : ℝ≥0) : ℝ) = A := Real.coe_toNNReal _ h_ne_zero_hyp_1368
  have he0 : 0 ≤ e := le_trans (Finset.sum_nonneg fun P _ => mul_nonneg (ω.nonneg P) (hg P)) IsSumExistsPred28
  have h_lt_hyp_2116 : 0 < S⁻¹ := inv_pos.2 hS0
  have h_mem_hyp_2552 : S⁻¹ ≤ 1 / 100 := by
    rw [inv_eq_one_div]; exact one_div_le_one_div_of_le (by norm_num) hS
  have hsS : S⁻¹ * S = 1 := inv_mul_cancel₀ hS0.ne'
  have h_mem_hyp_3632 : 1 / S = S⁻¹ := one_div S
  have h_step_hyp_51168 : 1 / (3 * S) = S⁻¹ / 3 := by rw [one_div, mul_inv]; ring
  have h_eq_hyp_8354 : ∀ P ∈ ω.S, ∀ E' : σ → towerBound → ZMod ((P : ℕ) ^ n), (MatrixLinearNs1134 fun o α => E' α o) →
      (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E').integrable_integral_eq_of_tendsto_lem = 0 := fun P hP E' h_exp_le_hyp_114 => w.combinatoricsGraphDef_32.convex_measure_eq_zero_of_zmod_lem_16 P (h7 P hP) (htP P hP).1 h_exp_le_hyp_114
  have h_step_hyp_26082 : ∀ P ∈ ω.S, ∀ E' : σ → towerBound → ZMod ((P : ℕ) ^ n), (MatrixLinearNs1134 fun o α => E' α o) →
      dist ((w.zmodZmodDef P y).convex_measure_le_lem_8 A.toNNReal) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E') ≤
        dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E') + 1 / (3 * S) := by
    intro P hP E' h_exp_le_hyp_114
    have h1 : dist ((w.zmodZmodDef P y).convex_measure_le_lem_8 A.toNNReal) ((w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E').convex_measure_le_lem_8 A.toNNReal) ≤
        dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E') := by
      simpa using (FilteredRingGrading.abs_integral_eq_lem_10 A.toNNReal).dist_le_mul (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E')
    have h2 := htail P hP E' h_exp_le_hyp_114
    rw [dist_comm] at h2
    exact (dist_triangle _ ((w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E').convex_measure_le_lem_8 A.toNNReal) _).trans (add_le_add h1 h2)
  have prop_fld_558 : S⁻¹ ^ 9 ≤ S⁻¹ / 2 := by
    have h_dvd_hyp_98 : S⁻¹ ^ 8 ≤ 1 / 2 :=
      le_trans (pow_le_of_le_one h_lt_hyp_2116.le (by linarith) (by norm_num)) (by linarith)
    calc S⁻¹ ^ 9 = S⁻¹ ^ 8 * S⁻¹ := pow_succ _ _
      _ ≤ 1 / 2 * S⁻¹ := by gcongr
      _ = S⁻¹ / 2 := by ring
  have hε : S⁻¹ ^ 9 < 1 := by linarith
  obtain ⟨P0, hP0, h_ne_zero_hyp_604, hg0⟩ := ConvexMeasureNs10.ConvexMeasureNs2124.sum_exists_lem_116 ω h_eq_hyp_3334 hε g hg IsSumExistsPred28
  have h_ne_zero_hyp_436 : g P0 ≤ e * (1 + 1 / S) := by
    refine hg0.trans ?_
    rw [div_le_iff₀ (by linarith), h_mem_hyp_3632]
    have linear_recurrence_eq_lem_486 : e * S⁻¹ ^ 9 ≤ e * (S⁻¹ / 2) := mul_le_mul_of_nonneg_left prop_fld_558 he0
    have linear_recurrence_eq_lem_500 : e * S⁻¹ * S⁻¹ ^ 9 ≤ e * S⁻¹ * (1 / 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg he0 h_lt_hyp_2116.le)
    have : e * (1 + S⁻¹) * (1 - S⁻¹ ^ 9) = e + e * S⁻¹ - e * S⁻¹ ^ 9 - e * S⁻¹ * S⁻¹ ^ 9 := by ring
    rw [this]; linarith
  have h_abs_hyp_26 : |(y.convex_measure_le_lem_8 A.toNNReal).integrable_integral_eq_of_tendsto_lem| ≤ e * (1 + 1 / S) + 1 / S := by
    have h_step_hyp_11198 : MatrixLinearNs1134 fun o α => E P0 α o := (hE P0 hP0).1
    have h1 := (PlacedTensorLiouville.MatrixLinearNs370.abs_le_lem_1176 (CoreArithmeticNs24.convex_measure_eq_lem_1214 _) ((w.zmodZmodDef P0 y).convex_measure_le_lem_8 A.toNNReal)
      (h_eq_hyp_8354 P0 hP0 (E P0) h_step_hyp_11198)).2
    have hm : ((w.zmodZmodDef P0 y).convex_measure_le_lem_8 A.toNNReal).integrable_integral_eq_of_tendsto_lem = (y.convex_measure_le_lem_8 A.toNNReal).integrable_integral_eq_of_tendsto_lem := by
      rw [← artin_galois_eq_of_prime_lem_4 w (hIn hP0), (artin_galois_eq_of_prime_lem_48 w (hIn hP0) _).1]
    rw [hm] at h1
    have h2 := h_step_hyp_26082 P0 hP0 (E P0) h_step_hyp_11198
    have det_eq_lem_132 : S⁻¹ ^ 2 + 1 / (3 * S) ≤ 1 / S := by rw [h_step_hyp_51168, h_mem_hyp_3632]; nlinarith
    linarith [h_ne_zero_hyp_604]
  have hyr : w.IsRat (y.convex_measure_le_lem_8 A.toNNReal).matrix_linear_eq_lem_3254 (A + (e * (1 + 1 / S) + 1 / S)) B := by
    refine (hy.convex_measure_le_lem_8 A.toNNReal).mono ?_ le_rfl
    rw [ha0]; linarith [h_abs_hyp_26]
  have h_le_hyp_12520 : A + (e * (1 + 1 / S) + 1 / S) ≤ S ^ 3 := by
    have h1 : e * (1 + 1 / S) ≤ (S + 1) * (1 + 1 / 100) :=
      mul_le_mul he (by rw [h_mem_hyp_3632]; linarith) (by positivity) (by linarith)
    have h2 : 1 / S ≤ 1 / 100 := by rw [h_mem_hyp_3632]; exact h_mem_hyp_2552
    nlinarith
  set Q : Nat.Primes → Prop := fun P => dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2 with h_step_hyp_55996
  set c0 : ℝ := S⁻¹ ^ 2 + S⁻¹ ^ 4 + 1 / (3 * S) with hc0
  have h_le_hyp_9722 : 0 ≤ c0 := by positivity
  have h_le_hyp_14184 : 0 ≤ A + (e * (1 + 1 / S) + 1 / S) + ν := by positivity
  refine ⟨(y.convex_measure_le_lem_8 A.toNNReal).matrix_linear_eq_lem_3254, fun P => g P + c0 + (if ¬ Q P then A + (e * (1 + 1 / S) + 1 / S) + ν else 0),
    hyr, ?_, ?_, ?_⟩
  · intro P
    dsimp only
    split_ifs <;> linarith [hg P]
  · dsimp only
    have hw : ∀ P, ω.w P * (g P + c0 + (if ¬ Q P then A + (e * (1 + 1 / S) + 1 / S) + ν else 0)) =
        ω.w P * g P + ω.w P * c0 + (if ¬ Q P then ω.w P * (A + (e * (1 + 1 / S) + 1 / S) + ν) else 0) := by
      intro P; split_ifs <;> ring
    rw [Finset.sum_congr rfl (fun P _ => hw P), Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
      ω.artin_galois_eq_of_sum_lem_26, ← Finset.sum_filter, ← Finset.sum_mul]
    have h_step_hyp_23802 : ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P ≤ S⁻¹ ^ 9 := by
      have h := h_eq_hyp_3334
      unfold ConvexMeasureNs10.ConvexMeasureNs2124 at h
      convert h using 3
    have h_step_hyp_34124 : 0 ≤ ∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P := Finset.sum_nonneg fun P _ => ω.nonneg P
    have hb : (∑ P ∈ ω.S.filter (fun P => ¬ Q P), ω.w P) * (A + (e * (1 + 1 / S) + 1 / S) + ν) ≤
        S⁻¹ ^ 9 * (2 * S ^ 3) := by
      have : A + (e * (1 + 1 / S) + 1 / S) + ν ≤ 2 * S ^ 3 := by nlinarith
      exact mul_le_mul h_step_hyp_23802 this h_le_hyp_14184 (by positivity)
    have core_arithmetic_eq_lem_23628 : S⁻¹ ^ 9 * (2 * S ^ 3) = 2 * S⁻¹ ^ 6 := by
      rw [show S⁻¹ ^ 9 * (2 * S ^ 3) = 2 * S⁻¹ ^ 6 * (S⁻¹ * S) ^ 3 by ring, hsS]; ring
    have hfin : c0 + 2 * S⁻¹ ^ 6 ≤ 1 / S := by
      rw [hc0, h_step_hyp_51168, h_mem_hyp_3632]
      have core_arithmetic_exists_lem_182 : S⁻¹ ^ 2 ≤ S⁻¹ / 100 := by nlinarith
      have core_arithmetic_exists_lem_1208 : S⁻¹ ^ 4 ≤ S⁻¹ / 100 := by
        have : S⁻¹ ^ 4 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one h_lt_hyp_2116.le (by linarith) (by norm_num)
        linarith
      have core_arithmetic_eq_lem_8902 : S⁻¹ ^ 6 ≤ S⁻¹ / 100 := by
        have : S⁻¹ ^ 6 ≤ S⁻¹ ^ 2 := pow_le_pow_of_le_one h_lt_hyp_2116.le (by linarith) (by norm_num)
        linarith
      linarith
    linarith
  · intro P hP E' h_exp_le_hyp_114
    dsimp only
    have h_step_hyp_26672 : w.zmodZmodDef P (y.convex_measure_le_lem_8 A.toNNReal).matrix_linear_eq_lem_3254 = ((w.zmodZmodDef P y).convex_measure_le_lem_8 A.toNNReal).matrix_linear_eq_lem_3254 := by
      rw [artin_galois_eq_of_prime_lem_76 w (hIn hP), artin_galois_eq_of_prime_lem_4 w (hIn hP)]
    rw [h_step_hyp_26672]
    have h_step_hyp_49948 : MatrixLinearNs1134 fun o α => E' α o := h_exp_le_hyp_114.1
    by_cases hq : Q P
    · have h1 := (PlacedTensorLiouville.MatrixLinearNs370.abs_le_lem_1176 (CoreArithmeticNs24.convex_measure_eq_lem_1214 _) ((w.zmodZmodDef P y).convex_measure_le_lem_8 A.toNNReal)
        (h_eq_hyp_8354 P hP E' h_step_hyp_49948)).1
      have h2 := h_step_hyp_26082 P hP E' h_step_hyp_49948
      have h_le_hyp_8702 : 0 ≤ 5 * tau_2 S := by unfold tau_2; positivity
      have hτ1 : 5 * tau_2 S ≤ 1 := by
        unfold tau_2
        have : S⁻¹ ^ 20 ≤ S⁻¹ := pow_le_of_le_one h_lt_hyp_2116.le (by linarith) (by norm_num)
        linarith
      have hd := w.combinatoricsGraphDef_32.log_card_le_of_prime_zmod_lem P (htP P hP).1 (ϱ := S) (fun α m μ => (htP P hP).2.1 α m μ) (hE P hP).1 h_step_hyp_49948
        h_le_hyp_8702 hτ1 (fun α => by have := AnalyticZeroFree.Field.Quantitative.convex_measure_ne_of_zmod_lem_10 w (hE P hP) h_exp_le_hyp_114 α; linarith)
      have h_log_le_hyp_998 : 0 ≤ (n : ℝ) * Real.log P := mul_nonneg (Nat.cast_nonneg _)
        (Real.log_nonneg (by exact_mod_cast (P.2.one_lt.le)))
      have hk := convex_measure_le_lem_1186 hS h_le_hyp_8702 le_rfl h_log_le_hyp_998 (htP P hP).2.2.1
      have hκ : 0 ≤ artinGaloisDef_72 (5 * tau_2 S) (n * Real.log P) := Real.sqrt_nonneg _
      have h3 : dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (E P)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E') ≤ S⁻¹ ^ 4 := by
        calc dist (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (E P)) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E')
            ≤ 4 * S * Fintype.card σ * artinGaloisDef_72 (5 * tau_2 S) (n * Real.log P) := hd
          _ ≤ 4 * S * S * artinGaloisDef_72 (5 * tau_2 S) (n * Real.log P) := by gcongr
          _ ≤ S⁻¹ ^ 4 := hk
      have hq' : dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (E P)) ≤ g P + S⁻¹ ^ 2 := hq
      have h4 : dist (w.zmodZmodDef P y) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E') ≤ g P + S⁻¹ ^ 2 + S⁻¹ ^ 4 :=
        (dist_triangle _ (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) (E P)) _).trans (add_le_add hq' h3)
      simp only [hq, not_true_eq_false, if_false, add_zero]
      rw [hc0]
      linarith
    · have hn1 : norm_integral_eq_of_measurable_lem (((w.zmodZmodDef P y).convex_measure_le_lem_8 A.toNNReal).matrix_linear_eq_lem_3254) ≤ A + (e * (1 + 1 / S) + 1 / S) := by
        rw [← h_step_hyp_26672, (artin_galois_eq_of_prime_lem_48 w (hIn hP) _).2]
        exact (hyr.range.abs_le_lem_2132 w.W.mass).1
      have hn2 := h_step_hyp_16176 P hP E' h_step_hyp_49948
      have h5 := convex_measure_le_lem_2196 (((w.zmodZmodDef P y).convex_measure_le_lem_8 A.toNNReal).matrix_linear_eq_lem_3254) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E')
      have core_arithmetic_eq_lem_23628 : dist (((w.zmodZmodDef P y).convex_measure_le_lem_8 A.toNNReal).matrix_linear_eq_lem_3254) (w.combinatoricsGraphDef_32.ideal_mem_of_mvpoly_poly_lem P n (a P) E') ≤
          A + (e * (1 + 1 / S) + 1 / S) + ν := h5.trans (add_le_add hn1 hn2)
      simp only [hq, not_false_eq_true, if_true]
      linarith [hg P]

end AnalyticZeroFree.Field.Quantitative
